//! h5i-app-shortener: a link shortener with proven unique slugs and
//! owner-only edits (h5i-dev/h5i#747).
//!
//! Anyone with an account shortens a URL under a slug they choose, or one
//! generated from a value the shell passes in. Only a link's owner retargets
//! or deletes it. Anyone resolves a slug, which counts a click. All users
//! share one space of slugs.
//!
//! Written in the subset of Rust that Charon and Aeneas translate to Lean:
//! no `?`, no closures, no `String`, loops over indices.

pub type Text = Vec<u8>;

/// The longest slug, in bytes.
pub const MAX_SLUG: usize = 32;

/// The longest target URL, in bytes.
pub const MAX_TARGET: usize = 2048;

/// Who is calling: an organization (the tenant) and a user in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Principal {
    pub org: u64,
    pub user: u64,
}

h5i_app_schema::schema! {
    mapping shortener_tables for h5i_app_shortener_kernel, writes Write, lean "../proofs/generated/Schema.lean";

    /// The whole state: every link.
    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct Snapshot {
        links: Vec<Link>,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Link in "links" {
        key { slug: Text }
        owner: u64,
        target: Text,
        clicks: u64,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    Shorten { slug: Text, target: Text },
    ShortenGenerated { seed: u64, target: Text },
    Retarget { slug: Text, target: Text },
    Delete { slug: Text },
    Resolve { slug: Text },
    ListMine,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Write {
    PutLink(Link),
    DelLink(Text),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Reply {
    /// The slug of the new link.
    Created(Text),
    Done,
    /// Where the slug points.
    Target(Text),
    Links(Vec<Link>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    BadSlug,
    BadTarget,
    SlugTaken,
    NotFound,
    Forbidden,
}

type Outcome = Result<(Vec<Write>, Reply), Error>;

fn one(w: Write) -> Vec<Write> {
    let mut ws = Vec::new();
    ws.push(w);
    ws
}

/// A slug has 1 to `MAX_SLUG` bytes.
pub fn slug_ok(s: &Text) -> bool {
    s.len() > 0 && s.len() <= MAX_SLUG
}

/// A target starts with `http://` or `https://` and has at most `MAX_TARGET`
/// bytes.
pub fn target_ok(t: &Text) -> bool {
    t.len() <= MAX_TARGET && is_http(t)
}

/// Whether `t` starts with `http://` or `https://`, byte by byte.
fn is_http(t: &Text) -> bool {
    if t.len() < 7 {
        return false;
    }
    if t[0] != b'h' || t[1] != b't' || t[2] != b't' || t[3] != b'p' {
        return false;
    }
    if t[4] == b':' {
        return t[5] == b'/' && t[6] == b'/';
    }
    if t[4] == b's' && t.len() >= 8 {
        return t[5] == b':' && t[6] == b'/' && t[7] == b'/';
    }
    false
}

/// One base-36 digit: `0-9`, then `a-z`.
fn digit(d: u64) -> u8 {
    if d < 10 { b'0' + d as u8 } else { b'a' + (d - 10) as u8 }
}

/// `seed` in base 36, most significant digit first: 1 to 13 bytes, so always
/// a valid slug.
pub fn encode_slug(seed: u64) -> Text {
    let mut rev = Vec::new();
    let mut n = seed;
    rev.push(digit(n % 36));
    n = n / 36;
    while n > 0 {
        rev.push(digit(n % 36));
        n = n / 36;
    }
    let mut out = Vec::new();
    let mut i = rev.len();
    while i > 0 {
        i -= 1;
        out.push(rev[i]);
    }
    out
}

pub fn find_link(ls: &Vec<Link>, slug: &Text) -> Option<Link> {
    let mut i = 0;
    while i < ls.len() {
        if ls[i].slug == *slug {
            return Some(ls[i].clone());
        }
        i += 1;
    }
    None
}

pub fn is_taken(ls: &Vec<Link>, slug: &Text) -> bool {
    let mut i = 0;
    while i < ls.len() {
        if ls[i].slug == *slug {
            return true;
        }
        i += 1;
    }
    false
}

/// A new link under `slug`, owned by `user`. Both ways of shortening end here,
/// so the slug, target and taken-slug checks exist once.
fn put_new(user: u64, s: &Snapshot, slug: Text, target: &Text) -> Outcome {
    if !slug_ok(&slug) {
        return Err(Error::BadSlug);
    }
    if !target_ok(target) {
        return Err(Error::BadTarget);
    }
    if is_taken(&s.links, &slug) {
        return Err(Error::SlugTaken);
    }
    let link = Link { slug: slug.clone(), owner: user, target: target.clone(), clicks: 0 };
    Ok((one(Write::PutLink(link)), Reply::Created(slug)))
}

fn shorten(user: u64, s: &Snapshot, slug: &Text, target: &Text) -> Outcome {
    put_new(user, s, slug.clone(), target)
}

fn shorten_generated(user: u64, s: &Snapshot, seed: u64, target: &Text) -> Outcome {
    put_new(user, s, encode_slug(seed), target)
}

fn retarget(user: u64, s: &Snapshot, slug: &Text, target: &Text) -> Outcome {
    if !target_ok(target) {
        return Err(Error::BadTarget);
    }
    match find_link(&s.links, slug) {
        None => Err(Error::NotFound),
        Some(l) => {
            if l.owner != user {
                Err(Error::Forbidden)
            } else {
                let new = Link { slug: slug.clone(), owner: l.owner, target: target.clone(), clicks: l.clicks };
                Ok((one(Write::PutLink(new)), Reply::Done))
            }
        }
    }
}

fn delete(user: u64, s: &Snapshot, slug: &Text) -> Outcome {
    match find_link(&s.links, slug) {
        None => Err(Error::NotFound),
        Some(l) => {
            if l.owner == user {
                Ok((one(Write::DelLink(slug.clone())), Reply::Done))
            } else {
                Err(Error::Forbidden)
            }
        }
    }
}

/// Anyone may resolve; the caller is never read. Counts a click, staying at
/// `u64::MAX` instead of wrapping.
fn resolve(s: &Snapshot, slug: &Text) -> Outcome {
    match find_link(&s.links, slug) {
        None => Err(Error::NotFound),
        Some(l) => {
            let clicks = if l.clicks == u64::MAX { l.clicks } else { l.clicks + 1 };
            let target = l.target.clone();
            let new = Link { slug: l.slug, owner: l.owner, target: l.target, clicks };
            Ok((one(Write::PutLink(new)), Reply::Target(target)))
        }
    }
}

fn list_mine(user: u64, s: &Snapshot) -> Outcome {
    let mut mine = Vec::new();
    let mut i = 0;
    while i < s.links.len() {
        if s.links[i].owner == user {
            mine.push(s.links[i].clone());
        }
        i += 1;
    }
    Ok((Vec::new(), Reply::Links(mine)))
}

/// The app logic: a command's writes and reply, or a refusal that commits
/// nothing.
pub fn transition(actor: &Principal, s: &Snapshot, cmd: &Command) -> Outcome {
    match cmd {
        Command::Shorten { slug, target } => shorten(actor.user, s, slug, target),
        Command::ShortenGenerated { seed, target } => shorten_generated(actor.user, s, *seed, target),
        Command::Retarget { slug, target } => retarget(actor.user, s, slug, target),
        Command::Delete { slug } => delete(actor.user, s, slug),
        Command::Resolve { slug } => resolve(s, slug),
        Command::ListMine => list_mine(actor.user, s),
    }
}

/// What one write does to the state; `schema!` builds `apply` from it.
fn apply_write(s: &mut Snapshot, w: Write) {
    match w {
        Write::PutLink(l) => Link::put(&mut s.links, l),
        Write::DelLink(slug) => s.links = Link::del(&s.links, slug),
    }
}

/// The table writes one write makes; `Storage.lean` will prove they store
/// what `apply` computes.
fn sql_write(w: &Write, out: &mut Vec<h5i_app_sql::Write>) {
    match w {
        Write::PutLink(l) => out.push(l.sql_put()),
        Write::DelLink(slug) => out.push(Link::sql_del(slug.clone())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn run(s: &Snapshot, user: u64, c: Command) -> (Snapshot, Result<Reply, Error>) {
        match transition(&Principal { org: 1, user }, s, &c) {
            Ok((ws, r)) => (apply(s, &ws), Ok(r)),
            Err(e) => (s.clone(), Err(e)),
        }
    }

    fn t(s: &str) -> Text {
        s.as_bytes().to_vec()
    }

    #[test]
    fn owners_and_slugs() {
        let s = Snapshot::default();
        let (s, r) = run(&s, 1, Command::Shorten { slug: t("docs"), target: t("https://h5i.dev") });
        assert_eq!(r, Ok(Reply::Created(t("docs"))));
        // Bob cannot take, retarget or delete Alice's slug.
        assert_eq!(run(&s, 2, Command::Shorten { slug: t("docs"), target: t("https://x.dev") }).1, Err(Error::SlugTaken));
        assert_eq!(run(&s, 2, Command::Retarget { slug: t("docs"), target: t("https://x.dev") }).1, Err(Error::Forbidden));
        assert_eq!(run(&s, 2, Command::Delete { slug: t("docs") }).1, Err(Error::Forbidden));
        // Resolving counts a click.
        let (s, r) = run(&s, 2, Command::Resolve { slug: t("docs") });
        assert_eq!(r, Ok(Reply::Target(t("https://h5i.dev"))));
        assert_eq!(s.links[0].clicks, 1);
        // Alice retargets, keeping the click, then deletes; the slug is free again.
        let (s, _) = run(&s, 1, Command::Retarget { slug: t("docs"), target: t("http://h5i.dev/manual") });
        assert_eq!(s.links[0].target, t("http://h5i.dev/manual"));
        assert_eq!(s.links[0].clicks, 1);
        let (s, r) = run(&s, 1, Command::Delete { slug: t("docs") });
        assert_eq!(r, Ok(Reply::Done));
        assert_eq!(run(&s, 2, Command::Resolve { slug: t("docs") }).1, Err(Error::NotFound));
        assert_eq!(run(&s, 2, Command::Shorten { slug: t("docs"), target: t("https://x.dev") }).1, Ok(Reply::Created(t("docs"))));
    }

    #[test]
    fn refusals() {
        let s = Snapshot::default();
        assert_eq!(run(&s, 1, Command::Shorten { slug: t(""), target: t("https://a.b") }).1, Err(Error::BadSlug));
        assert_eq!(run(&s, 1, Command::Shorten { slug: vec![b'a'; 33], target: t("https://a.b") }).1, Err(Error::BadSlug));
        assert_eq!(run(&s, 1, Command::Shorten { slug: t("a"), target: t("ftp://a.b") }).1, Err(Error::BadTarget));
        assert_eq!(run(&s, 1, Command::Shorten { slug: t("a"), target: t("https:/a") }).1, Err(Error::BadTarget));
        assert_eq!(run(&s, 1, Command::Retarget { slug: t("a"), target: t("https://a.b") }).1, Err(Error::NotFound));
    }

    #[test]
    fn generated_and_listed() {
        assert_eq!(encode_slug(0), t("0"));
        assert_eq!(encode_slug(35), t("z"));
        assert_eq!(encode_slug(36), t("10"));
        assert_eq!(encode_slug(u64::MAX).len(), 13);
        let s = Snapshot::default();
        let (s, r) = run(&s, 1, Command::ShortenGenerated { seed: 36, target: t("https://a.b") });
        assert_eq!(r, Ok(Reply::Created(t("10"))));
        assert_eq!(run(&s, 2, Command::ShortenGenerated { seed: 36, target: t("https://c.d") }).1, Err(Error::SlugTaken));
        let (s, _) = run(&s, 2, Command::Shorten { slug: t("bob"), target: t("https://c.d") });
        match run(&s, 1, Command::ListMine).1 {
            Ok(Reply::Links(ls)) => assert_eq!(ls.len(), 1),
            r => panic!("{r:?}"),
        }
    }

    #[test]
    fn clicks_stop_at_the_top() {
        let full = Link { slug: t("a"), owner: 1, target: t("https://a.b"), clicks: u64::MAX };
        let s = Snapshot { links: vec![full] };
        let (s, _) = run(&s, 2, Command::Resolve { slug: t("a") });
        assert_eq!(s.links[0].clicks, u64::MAX);
    }
}
