//! Spike: can `schema!` key a table by text (the slug)? Only enough kernel to
//! extract the `links` table and its generated put/delete lemmas. Replaced by
//! the real shortener once this proves.

pub type Text = Vec<u8>;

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
    Put { slug: Text, target: Text },
    Del { slug: Text },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Write {
    PutLink(Link),
    DelLink(Text),
}

/// One step: the writes it makes. Never refuses; the spike only exercises the
/// table operations.
pub fn transition(_s: &Snapshot, cmd: &Command) -> Vec<Write> {
    let mut ws = Vec::new();
    match cmd {
        Command::Put { slug, target } => {
            ws.push(Write::PutLink(Link { slug: slug.clone(), owner: 0, target: target.clone(), clicks: 0 }))
        }
        Command::Del { slug } => ws.push(Write::DelLink(slug.clone())),
    }
    ws
}

/// What one write does to the state; `schema!` builds `apply` from it.
fn apply_write(s: &mut Snapshot, w: Write) {
    match w {
        Write::PutLink(l) => Link::put(&mut s.links, l),
        Write::DelLink(slug) => s.links = Link::del(&s.links, slug),
    }
}

/// The table writes one write makes.
fn sql_write(w: &Write, out: &mut Vec<h5i_app_sql::Write>) {
    match w {
        Write::PutLink(l) => out.push(l.sql_put()),
        Write::DelLink(slug) => out.push(Link::sql_del(slug.clone())),
    }
}
