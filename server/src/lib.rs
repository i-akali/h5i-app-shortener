//! The shortener's shell: moves data between the kernel, PostgreSQL and JSON.
//! It decides nothing.

use axum::extract::{Path, State};
use axum::http::{header, HeaderValue, StatusCode};
use axum::response::{IntoResponse, Response};
use axum::routing::get;
use axum::Router;
use h5i_app_core::{Kernel, TenantId};
use h5i_app_json::Value as Out;
use h5i_app_pg::{DbError, Engine, ReplyCodec, Store, Tx};
use h5i_app_shortener_kernel as k;
use serde::{Deserialize, Serialize};
use std::sync::Arc;

/// Marker type the framework's traits hang off.
pub struct Shortener;

impl Kernel for Shortener {
    type Principal = k::Principal;
    type Snapshot = k::Snapshot;
    type Command = k::Command;
    type WriteSet = Vec<k::Write>;
    type Reply = k::Reply;
    type Error = k::Error;

    // One shared space: every user sees the same slugs, whatever org their
    // token names.
    fn tenant(_actor: &k::Principal) -> TenantId {
        TenantId(0)
    }

    fn transition(actor: &k::Principal, snap: &k::Snapshot, cmd: &k::Command) -> Result<(Vec<k::Write>, k::Reply), k::Error> {
        k::transition(actor, snap, cmd)
    }

    fn apply(snap: &k::Snapshot, ws: &Vec<k::Write>) -> k::Snapshot {
        k::apply(snap, ws)
    }
}

pub fn principal(org: u64, user: u64) -> k::Principal {
    k::Principal { org, user }
}

/// Who follows a link with `GET /{slug}`. `resolve` never reads the caller, so
/// this choice affects nothing.
pub fn anonymous() -> k::Principal {
    principal(0, 0)
}

// The `links` table, from the kernel's `schema!`.
h5i_app_shortener_kernel::shortener_tables!(Shortener);

pub struct LinkStore;

impl Store<Shortener> for LinkStore {
    fn ddl() -> Vec<String> {
        schema_ddl()
    }

    fn tables() -> Vec<&'static str> {
        schema_tables()
    }

    // Rows decode with the kernel's `decode`; writes go through `sql_writes`.
    // `Storage.lean` proves the store holds what `apply` computes.
    async fn load(tx: &Tx<'_>, t: TenantId) -> Result<k::Snapshot, DbError> {
        schema_load(tx, t).await
    }

    async fn write(tx: &Tx<'_>, t: TenantId, ws: &Vec<k::Write>) -> Result<(), DbError> {
        schema_store(tx, t, ws).await
    }
}

/// A seed for a generated slug. Collisions refuse with `slug_taken`, and the
/// client retries.
fn random_seed() -> u64 {
    use std::hash::{BuildHasher, RandomState};
    RandomState::new().hash_one(std::time::SystemTime::now())
}

/// The JSON a client sends, e.g. `{"cmd":"shorten","slug":"docs","target":"https://h5i.dev"}`.
/// Without `slug`, the server picks one.
#[derive(Deserialize)]
#[serde(tag = "cmd", rename_all = "snake_case", deny_unknown_fields)]
enum CommandJson {
    Shorten { slug: Option<String>, target: String },
    Retarget { slug: String, target: String },
    Delete { slug: String },
    Resolve { slug: String },
    ListMine,
}

impl From<CommandJson> for k::Command {
    fn from(c: CommandJson) -> Self {
        match c {
            CommandJson::Shorten { slug: Some(slug), target } => {
                k::Command::Shorten { slug: slug.into_bytes(), target: target.into_bytes() }
            }
            CommandJson::Shorten { slug: None, target } => {
                k::Command::ShortenGenerated { seed: random_seed(), target: target.into_bytes() }
            }
            CommandJson::Retarget { slug, target } => k::Command::Retarget { slug: slug.into_bytes(), target: target.into_bytes() },
            CommandJson::Delete { slug } => k::Command::Delete { slug: slug.into_bytes() },
            CommandJson::Resolve { slug } => k::Command::Resolve { slug: slug.into_bytes() },
            CommandJson::ListMine => k::Command::ListMine,
        }
    }
}

fn link_json(l: &k::Link) -> Out {
    Out::obj([
        ("slug", Out::Str(l.slug.clone())),
        ("owner", l.owner.into()),
        ("target", Out::Str(l.target.clone())),
        ("clicks", l.clicks.into()),
    ])
}

impl h5i_app_http::Api<Shortener> for LinkStore {
    fn decode_command(body: serde_json::Value) -> Result<k::Command, String> {
        serde_json::from_value::<CommandJson>(body).map(Into::into).map_err(|e| e.to_string())
    }

    fn encode_reply(r: &k::Reply) -> Out {
        match r {
            k::Reply::Created(slug) => Out::obj([("slug", Out::Str(slug.clone()))]),
            k::Reply::Done => Out::obj([("ok", true.into())]),
            k::Reply::Target(t) => Out::obj([("target", Out::Str(t.clone()))]),
            k::Reply::Links(ls) => Out::Arr(ls.iter().map(link_json).collect()),
        }
    }

    fn encode_error(e: &k::Error) -> (StatusCode, Out) {
        let (status, code) = match e {
            k::Error::BadSlug => (StatusCode::UNPROCESSABLE_ENTITY, "bad_slug"),
            k::Error::BadTarget => (StatusCode::UNPROCESSABLE_ENTITY, "bad_target"),
            k::Error::SlugTaken => (StatusCode::CONFLICT, "slug_taken"),
            k::Error::NotFound => (StatusCode::NOT_FOUND, "not_found"),
            k::Error::Forbidden => (StatusCode::FORBIDDEN, "forbidden"),
        };
        (status, h5i_app_http::error_body(code))
    }
}

/// Stored replies for idempotent retries.
#[derive(Serialize, Deserialize)]
enum StoredReply {
    Created(Vec<u8>),
    Done,
    Target(Vec<u8>),
    Links(Vec<(Vec<u8>, u64, Vec<u8>, u64)>),
}

impl ReplyCodec<Shortener> for LinkStore {
    fn fingerprint(cmd: &k::Command) -> Vec<u8> {
        format!("{cmd:?}").into_bytes()
    }

    fn scope(actor: &k::Principal) -> String {
        format!("u{}", actor.user)
    }

    fn encode(r: &k::Reply) -> Vec<u8> {
        let stored = match r {
            k::Reply::Created(slug) => StoredReply::Created(slug.clone()),
            k::Reply::Done => StoredReply::Done,
            k::Reply::Target(t) => StoredReply::Target(t.clone()),
            k::Reply::Links(ls) => {
                StoredReply::Links(ls.iter().map(|l| (l.slug.clone(), l.owner, l.target.clone(), l.clicks)).collect())
            }
        };
        serde_json::to_vec(&stored).expect("stored replies serialize")
    }

    fn decode(b: &[u8]) -> Result<k::Reply, String> {
        Ok(match serde_json::from_slice(b).map_err(|e| e.to_string())? {
            StoredReply::Created(slug) => k::Reply::Created(slug),
            StoredReply::Done => k::Reply::Done,
            StoredReply::Target(t) => k::Reply::Target(t),
            StoredReply::Links(ls) => k::Reply::Links(
                ls.into_iter().map(|(slug, owner, target, clicks)| k::Link { slug, owner, target, clicks }).collect(),
            ),
        })
    }
}

/// `GET /{slug}`: run `Resolve` (which counts the click) and answer `302` to
/// the target, or `404` when there is no such link.
pub fn redirect_router(engine: Arc<Engine<Shortener, LinkStore>>) -> Router {
    Router::new().route("/{slug}", get(redirect)).with_state(engine)
}

async fn redirect(State(engine): State<Arc<Engine<Shortener, LinkStore>>>, Path(slug): Path<String>) -> Response {
    let cmd = k::Command::Resolve { slug: slug.into_bytes() };
    match engine.execute(&anonymous(), &cmd).await {
        Ok(Ok(k::Reply::Target(t))) => match HeaderValue::from_bytes(&t) {
            Ok(location) => (StatusCode::FOUND, [(header::LOCATION, location)]).into_response(),
            // A target with bytes a header cannot carry.
            Err(_) => StatusCode::BAD_GATEWAY.into_response(),
        },
        Ok(Err(k::Error::NotFound)) => StatusCode::NOT_FOUND.into_response(),
        Ok(_) => StatusCode::INTERNAL_SERVER_ERROR.into_response(),
        Err(e) => {
            tracing::error!(error = %e, "redirect failed");
            StatusCode::SERVICE_UNAVAILABLE.into_response()
        }
    }
}
