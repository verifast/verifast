// An attribute proc macro that re-emits its input without its `#[cfg(..)]` attributes, keeping the spans: rustc then
// compiles code that a `#[cfg]` in the source removes. Used by cfg_removed_disagree_*.rs.
extern crate proc_macro;
use proc_macro::{Delimiter, Group, TokenStream, TokenTree};

fn strip(ts: TokenStream) -> TokenStream {
    let toks: Vec<TokenTree> = ts.into_iter().collect();
    let mut out: Vec<TokenTree> = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        if let TokenTree::Punct(p) = &toks[i] {
            if p.as_char() == '#' && i + 1 < toks.len() {
                if let TokenTree::Group(g) = &toks[i + 1] {
                    if g.delimiter() == Delimiter::Bracket {
                        if let Some(TokenTree::Ident(id)) = g.stream().into_iter().next() {
                            if id.to_string() == "cfg" {
                                i += 2;
                                continue;
                            }
                        }
                    }
                }
            }
        }
        match &toks[i] {
            TokenTree::Group(g) => {
                let mut ng = Group::new(g.delimiter(), strip(g.stream()));
                ng.set_span(g.span());
                out.push(TokenTree::Group(ng));
            }
            t => out.push(t.clone()),
        }
        i += 1;
    }
    out.into_iter().collect()
}

#[proc_macro_attribute]
pub fn strip_cfg(_attr: TokenStream, item: TokenStream) -> TokenStream {
    strip(item)
}
