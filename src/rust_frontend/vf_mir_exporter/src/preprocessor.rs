#[derive(Copy, Clone, Debug)]
pub struct SrcPos {
    pub line: i32,     // 1-based
    pub column: i32,   // 1-based
    pub byte_pos: u32, // 0-based
}

impl SrcPos {
    pub fn is_dummy(&self) -> bool {
        self.line == -1 || self.column == -1
    }
}

struct TextIterator<'a> {
    chars: std::iter::Peekable<std::str::Chars<'a>>,
    src_pos: u32,
    pos: SrcPos,
    last_char_was_cr: bool,
}

impl<'a> TextIterator<'a> {
    fn peek(&mut self) -> Option<char> {
        match self.chars.peek() {
            None => None,
            Some(c) => Some(*c),
        }
    }

    fn next(&mut self) -> Option<char> {
        match self.chars.next() {
            None => None,
            Some(c) => {
                let len: u32 = c.len_utf8().try_into().unwrap();
                self.src_pos += len;
                self.pos.byte_pos += len;
                match c {
                    '\r' => {
                        self.last_char_was_cr = true;
                        self.pos.line += 1;
                        self.pos.column = 1;
                    }
                    '\n' => {
                        if self.last_char_was_cr {
                            self.pos.byte_pos -= 1; // rustc normalizes CRLF to LF
                        } else {
                            self.pos.line += 1;
                            self.pos.column = 1;
                        }
                        self.last_char_was_cr = false;
                    }
                    c => {
                        self.last_char_was_cr = false;
                        self.pos.column += 1;
                    }
                };
                Some(c)
            }
        }
    }
}

#[derive(Copy, Clone, PartialEq, Debug)]
pub enum GhostRangeKind {
    Regular,
    BlockDecls, // This ghost range contains the ghost decls of a block with ghost decls.
    LoopSpec,
    GenericArgs,
    Mut,
}

#[derive(Debug)]
pub struct GhostRange {
    in_fn_body: bool,
    pub kind: GhostRangeKind,
    pub block_end: Option<SrcPos>, // The position of the closing brace of the block with ghost decls.
    pub end_of_preceding_token: SrcPos,
    start: SrcPos,
    end: SrcPos,
    contents: String,
    span: Option<rustc_span::Span>,
    /// The position (in the text that rustc sees) of the ghost command tag that the preprocessor wrote for this range,
    /// if any, and of the tag that it wrote before the closing brace of a block of ghost declarations. (Without tags, see
    /// preprocess_without_tags, where they would be.)
    pub tag: Option<u32>,
    pub block_end_tag: Option<u32>,
}

impl GhostRange {
    pub fn is_dummy(&self) -> bool {
        self.start.is_dummy() || self.end.is_dummy()
    }
    pub fn set_span(&mut self, source_file_start_pos: rustc_span::BytePos) {
        use rustc_span::{BytePos, Span, SyntaxContext};
        self.span = if self.is_dummy() {
            None
        } else {
            Some(Span::new(
                source_file_start_pos + BytePos(self.start.byte_pos),
                source_file_start_pos + BytePos(self.end.byte_pos),
                SyntaxContext::root(),
                None,
            ))
        };
    }
    pub fn block_end_span(&self) -> rustc_span::Span {
        let start_span = self.span.unwrap();
        let end_byte_pos = self.block_end.unwrap().byte_pos;
        use rustc_span::{BytePos, Span, SyntaxContext};
        let source_file_start_pos = start_span.lo() - BytePos(self.start.byte_pos);
        Span::new(
            source_file_start_pos + BytePos(end_byte_pos),
            source_file_start_pos + BytePos(end_byte_pos + 1),
            SyntaxContext::root(),
            None,
        )
    }
    pub fn span(&self) -> Option<rustc_span::Span> {
        self.span
    }
    pub fn contents(&self) -> &str {
        &self.contents
    }
    pub fn start_pos(&self) -> SrcPos {
        self.start
    }
    pub fn end_pos(&self) -> SrcPos {
        self.end
    }
}

fn ghost_range_kind_of_ghost_range_contents(contents: &str) -> GhostRangeKind {
    let trimmed_contents = contents.trim_ascii_start();
    if trimmed_contents.starts_with("pred ")
        || trimmed_contents.starts_with("lem ")
        || trimmed_contents.starts_with("lem_auto ")
        || trimmed_contents.starts_with("lem_auto(")
        || trimmed_contents.starts_with("let_lft ")
    {
        GhostRangeKind::BlockDecls
    } else if trimmed_contents.starts_with("req ") {
        GhostRangeKind::LoopSpec
    } else {
        GhostRangeKind::Regular
    }
}

/// If a ghost range occurs at the toplevel before the first token in a file,
/// the preprocessor inserts `#[allow(warnings)]`. This is necessary, in case
/// the file is a module, to ensure that the module's body span includes the
/// ghost range. (The body span extends from the first to the last token in
/// the file.)
const VF_SYNTHETIC_FIRST_TOKENS: &str = "#[allow(warnings)]";
const VF_SYNTHETIC_FIRST_TOKENS_LEN: u32 = VF_SYNTHETIC_FIRST_TOKENS.len() as u32;
const VF_GHOST_CMD_TAG: &str = "crate::VeriFast_ghost_command();";
const VF_GHOST_CMD_TAG_LEN: u32 = VF_GHOST_CMD_TAG.len() as u32;

/// SOUNDNESS: for rustc without VeriFast, the ghost command tags are not there. Going by the tokens of the preprocessed
/// text `output`, the tags that are refused, with why:
/// - in the arguments of a macro or of an attribute, or in a pattern of a macro_rules: which tokens there are can matter
///   (`wrap! { #[cfg(kani)] //@ assert true; { return 0; } }`: the macro's output has the attribute on the tag, so the
///   block that rustc removes is compiled),
/// - that follow an outer attribute: the attribute would be that of the tag instead of that of the code after it,
/// - that follow any token other than `;`, `{`, `}` or the `]` of an inner attribute: there, the tag need not be a
///   statement of its own. After `return` (`return //@ assert true;` then `g();`), the tag is what is returned, and the
///   code after it is dead to VeriFast but not to rustc. In the body of a macro_rules, the token before the tag can be
///   the end of an attribute that comes in through a variable (`$(#[$a])* //@ assert true;`, or `$h $a` with the tts `#`
///   and `[cfg(kani)]`), which is not seen as an attribute here,
/// - in or right after a `${..}` (a metavariable expression of a macro): `${ignore($x)}` expands to nothing, so in
///   `#[cfg(kani)] ${ignore($x)} //@ assert true;` the attribute is that of the tag after expansion, although the token
///   before the tag is a `}`. In the body of a macro, every other token is either copied as it is, or is part of a
///   variable (`$x`, `$crate`, `$$`), which ends in a name or a `$`, or of a repetition (`$(..)*`), which ends in `*`,
///   `+` or `?`, and these are refused by the rule above. So the token before a tag that is let through is still the
///   token before it after expansion,
/// - in an inline `const { .. }` block or in the length of an array `[x; ..]`: that code is not part of the fn's body,
///   so VeriFast would not run the ghost command at all.
/// Each is given as (position in the text that rustc sees, which has CRLF as LF; length; message).
pub fn misplaced_tags(output: &str) -> Vec<(u32, u32, &'static str)> {
    use rustc_lexer::TokenKind;
    #[derive(Clone, Copy, PartialEq)]
    enum Group {
        Code,
        Opaque,     // The arguments of a macro or of an attribute, or a pattern of a macro_rules
        MacroRules, // The rules of a macro_rules
        MetaVarExpr, // `${..}`
        Const,       // An inline `const { .. }`, or an array `[x; ..]` once its `;` is seen
    }
    #[derive(Clone, Copy, PartialEq)]
    enum Attribute {
        No,
        Outer, // `#[..]`
        Inner, // `#![..]`
    }
    // Idents that are not the name of a macro if a `!` follows. (As a raw identifier, they can be.)
    const KEYWORDS: [&str; 13] =
        ["if", "return", "match", "while", "in", "break", "else", "let", "mut", "as", "move", "const", "yield"];
    // rustc's position of output offset `offset`: rustc reads `\r\n` as `\n`.
    let rustc_pos = |offset: usize| (offset - output[..offset].matches("\r\n").count()) as u32;
    let mut errors = Vec::new();
    // With the attribute that the group is that of, if any, and whether it is a `[..]`
    let mut groups: Vec<(Group, Attribute, bool)> = Vec::new();
    // The last three tokens, not counting whitespace and comments; whether the last one is a name.
    let mut last: [&str; 3] = ["", "", ""];
    let mut last_is_name = [false; 3];
    // The attribute that the last token ends, if any.
    let mut after_attribute = Attribute::No;
    // Whether the last token ends a `${..}`.
    let mut after_meta_var_expr = false;
    let mut pos = rustc_lexer::strip_shebang(output).unwrap_or(0);
    for token in rustc_lexer::tokenize(&output[pos..], rustc_lexer::FrontmatterAllowed::No) {
        let start = pos;
        pos += token.len as usize;
        let text = &output[start..pos];
        match token.kind {
            TokenKind::Whitespace | TokenKind::LineComment { .. } | TokenKind::BlockComment { .. } => continue,
            _ => {}
        }
        if text == "crate" && output[start..].starts_with(VF_GHOST_CMD_TAG) {
            let message = if groups.iter().any(|(group, _, _)| *group == Group::Opaque)
                || groups.last().is_some_and(|(group, _, _)| *group == Group::MacroRules)
            {
                Some("Ghost commands are not supported in the arguments of a macro")
            } else if after_meta_var_expr || groups.iter().any(|(group, _, _)| *group == Group::MetaVarExpr) {
                Some("Ghost commands are not supported in or right after a `${..}` of a macro: it can expand to nothing")
            } else if groups.iter().any(|(group, _, _)| *group == Group::Const) {
                Some("Ghost commands are not supported in a `const { .. }` block or an array length: VeriFast does not verify that code as part of the function")
            } else if after_attribute == Attribute::Outer {
                Some("Ghost commands are not supported between an attribute and the code that it is for")
            } else if !(matches!(last[2], ";" | "{" | "}") || after_attribute == Attribute::Inner) {
                Some("Ghost commands are only supported where a statement can start: after `;`, `{`, `}` or an inner attribute")
            } else {
                None
            };
            if let Some(message) = message {
                errors.push((rustc_pos(start), VF_GHOST_CMD_TAG_LEN, message));
            }
        }
        after_attribute = Attribute::No;
        after_meta_var_expr = false;
        match text {
            "(" | "[" | "{" => {
                let attribute = if text != "[" {
                    Attribute::No
                } else if last[2] == "#" {
                    Attribute::Outer
                } else if last[1] == "#" && last[2] == "!" {
                    Attribute::Inner
                } else {
                    Attribute::No
                };
                // In the rules of a macro, the name of another one can be `${concat(..)}` or a repetition such as `$($x)*`.
                let is_macro = last[2] == "!" && (last_is_name[1] || matches!(last[1], "}" | "*" | "+" | "?"));
                let is_macro_rules = last_is_name[2] && last[1] == "!" && last[0] == "macro_rules";
                let is_decl_macro = last_is_name[2] && last[1] == "macro";
                let group = match groups.last() {
                    Some((Group::MacroRules, _, _)) => {
                        if last[1] == "=" && last[2] == ">" { Group::Code } else { Group::Opaque }
                    }
                    _ if is_macro_rules => Group::MacroRules,
                    _ if attribute != Attribute::No || is_macro || is_decl_macro => Group::Opaque,
                    _ if text == "{" && last[2] == "$" => Group::MetaVarExpr,
                    _ if text == "{" && last[2] == "const" => Group::Const,
                    _ => Group::Code,
                };
                groups.push((group, attribute, text == "["));
            }
            ")" | "]" | "}" => {
                if let Some((group, attribute, _)) = groups.pop() {
                    after_attribute = attribute;
                    after_meta_var_expr = group == Group::MetaVarExpr;
                }
            }
            ";" => {
                // In code, a `;` right in a `[..]` is that of an array `[x; n]`: what follows is the length.
                if let Some(top) = groups.last_mut() {
                    if top.0 == Group::Code && top.2 {
                        top.0 = Group::Const;
                    }
                }
            }
            _ => {}
        }
        last = [last[1], last[2], text];
        let is_name = match token.kind {
            // The variable of a macro can have a keyword as its name, as in `$match! { .. }`.
            TokenKind::Ident => last[1] == "$" || !KEYWORDS.contains(&text),
            TokenKind::RawIdent => true,
            _ => false,
        };
        last_is_name = [last_is_name[1], last_is_name[2], is_name];
    }
    errors
}

pub fn preprocess(
    input: &str,
    read_only: bool,
    directives: &mut Vec<Box<GhostRange>>,
    ghost_ranges: &mut Vec<Box<GhostRange>>,
) -> String {
    preprocess_with(input, read_only, true, directives, ghost_ranges)
}

/// The text that rustc would read without the ghost command tags (everything else that the preprocessor does is done),
/// and the positions in it where the tags would be. See tag_free_expansion.
pub fn preprocess_without_tags(input: &str) -> (String, Vec<u32>) {
    let mut ghost_ranges = Vec::new();
    let output = preprocess_with(input, false, false, &mut Vec::new(), &mut ghost_ranges);
    let positions = ghost_ranges.iter().flat_map(|gr| [gr.tag, gr.block_end_tag]).flatten().collect();
    (output, positions)
}

fn preprocess_with(
    input: &str,
    read_only: bool,
    with_tags: bool,
    directives: &mut Vec<Box<GhostRange>>,
    ghost_ranges: &mut Vec<Box<GhostRange>>,
) -> String {
    let input_starts_with_bom = input.starts_with("\u{feff}");
    let mut cs = TextIterator {
        chars: input.chars().peekable(),
        src_pos: 0,
        pos: SrcPos {
            line: 1,
            column: 1,
            byte_pos: 0,
        },
        last_char_was_cr: false,
    };
    if input_starts_with_bom {
        cs.chars.next(); // rustc removes BOM; we need to skip it to keep the byte positions correct
    }
    let mut output = String::new();
    let mut inside_word = false;
    let mut brace_depth = 0;
    let mut bracket_depth = 0;
    let mut last_token_was_fn = false;
    let mut next_block_is_fn_body = false;
    let mut fn_body_brace_depth = -1;
    let mut inside_whitespace = true;
    let mut start_of_whitespace = cs.pos; // Only meaningful when inside whitespace. Note: comments
                                          // count as whitespace.
    let mut ghost_range_seen_since_last_token = false;
    let mut start_of_block: SrcPos = cs.pos; // Only meaningful when inside a block.
    struct OpenBlock {
        start_ghost_range_index: usize, // An index into `ghost_ranges`
        brace_depth: i32,               // The number of *enclosing* blocks.
    }
    let mut open_blocks: Vec<OpenBlock> = Vec::new();
    loop {
        let was_inside_word = inside_word;
        inside_word = false;
        let was_inside_whitespace = inside_whitespace;
        inside_whitespace = false;
        let old_last_token_was_fn = last_token_was_fn;
        last_token_was_fn = false;
        match cs.peek() {
            None => {
                if !open_blocks.is_empty() {
                    let last = open_blocks.last().unwrap();
                    panic!(
                        "EOF inside block starting at {}:{}",
                        ghost_ranges[last.start_ghost_range_index].start.line,
                        ghost_ranges[last.start_ghost_range_index].start.column
                    );
                }
                if !read_only {
                    output.push_str("\n\nconst fn VeriFast_ghost_command() {}\nfn VeriFast_alloc<T>() -> *mut T { VeriFast_alloc() }\nfn VF_free<T>(_ptr: *mut T) {}\n");
                }
                return output;
            }
            Some(c) => {
                match c {
                    ';' => {
                        cs.next();
                        output.push(c);
                        if bracket_depth == 0 { // We are not inside an array type [T; N].
                            next_block_is_fn_body = false;
                        }
                    }
                    '{' => {
                        start_of_block = cs.pos;
                        cs.next();
                        output.push('{');
                        if next_block_is_fn_body {
                            if fn_body_brace_depth == -1 {
                                fn_body_brace_depth = brace_depth;
                            }
                            next_block_is_fn_body = false;
                        }
                        brace_depth += 1;
                    }
                    '}' => {
                        if let Some(last) = open_blocks.last() {
                            if last.brace_depth == brace_depth {
                                let ghost_range = &mut ghost_ranges[last.start_ghost_range_index];
                                ghost_range.block_end = Some(cs.pos);
                                open_blocks.pop();
                                if !read_only && ghost_range.kind == GhostRangeKind::BlockDecls {
                                    ghost_range.block_end_tag = Some(cs.pos.byte_pos);
                                    if with_tags {
                                        output.push_str(VF_GHOST_CMD_TAG);
                                        cs.pos.byte_pos += VF_GHOST_CMD_TAG_LEN;
                                    }
                                }
                            }
                        }
                        cs.next();
                        brace_depth -= 1;
                        if fn_body_brace_depth == brace_depth {
                            fn_body_brace_depth = -1;
                        }
                        output.push('}');
                    }
                    '[' => {
                        cs.next();
                        output.push('[');
                        bracket_depth += 1;
                    }
                    ']' => {
                        cs.next();
                        output.push(']');
                        bracket_depth -= 1;
                    }
                    '/' => {
                        cs.next();
                        match cs.peek() {
                            Some('/') => {
                                cs.next();
                                last_token_was_fn = old_last_token_was_fn;
                                inside_whitespace = true;
                                if !was_inside_whitespace {
                                    start_of_whitespace = cs.pos;
                                    start_of_whitespace.byte_pos -= 2;
                                    start_of_whitespace.column -= 2;
                                    ghost_range_seen_since_last_token = false;
                                }
                                match cs.peek() {
                                    Some('@') => {
                                        cs.next();
                                        cs.pos.byte_pos -= 3;
                                        cs.pos.column -= 3;
                                        let start = cs.pos;
                                        let in_fn_body = fn_body_brace_depth != -1;
                                        let mut tag = None;
                                        if !read_only {
                                            if in_fn_body {
                                                tag = Some(cs.pos.byte_pos);
                                                if with_tags {
                                                    output.push_str(VF_GHOST_CMD_TAG);
                                                    cs.pos.byte_pos += VF_GHOST_CMD_TAG_LEN;
                                                }
                                            } else if start_of_whitespace.byte_pos == 0 {
                                                output.push_str(VF_SYNTHETIC_FIRST_TOKENS);
                                                cs.pos.byte_pos += VF_SYNTHETIC_FIRST_TOKENS_LEN;
                                            }
                                        }
                                        let mut contents = String::new();
                                        output.push_str("//@");
                                        contents.push_str("//@");
                                        cs.pos.byte_pos += 3;
                                        cs.pos.column += 3;
                                        let end;
                                        loop {
                                            match cs.peek() {
                                                None => {
                                                    end = cs.pos;
                                                    break;
                                                }
                                                Some(c) => {
                                                    output.push(c);

                                                    if c == '\r' || c == '\n' {
                                                        end = SrcPos {
                                                            byte_pos: cs.pos.byte_pos - 1,
                                                            ..cs.pos
                                                        };
                                                        cs.next();
                                                        break;
                                                    } else {
                                                        contents.push(c);
                                                        cs.next();
                                                    }
                                                }
                                            }
                                        }
                                        let kind = 
                                            if in_fn_body
                                            && start_of_whitespace.byte_pos
                                                == start_of_block.byte_pos + 1
                                            && !ghost_range_seen_since_last_token
                                        { 
                                            ghost_range_kind_of_ghost_range_contents(
                                                contents.strip_prefix("//@").unwrap(),
                                            )
                                        } else {
                                            GhostRangeKind::Regular
                                        };
                                        if kind != GhostRangeKind::Regular {
                                            open_blocks.push(OpenBlock {
                                                start_ghost_range_index: ghost_ranges.len(),
                                                brace_depth: brace_depth,
                                            });
                                        }
                                        ghost_ranges.push(Box::new(GhostRange {
                                            in_fn_body,
                                            end_of_preceding_token: start_of_whitespace,
                                            start,
                                            end,
                                            contents,
                                            span: None,
                                            kind,
                                            block_end: None,
                                            tag,
                                            block_end_tag: None,
                                        }));
                                        ghost_range_seen_since_last_token = true;
                                    }
                                    Some('~') => {
                                        cs.next();
                                        cs.pos.byte_pos -= 3;
                                        cs.pos.column -= 3;
                                        let start = cs.pos;
                                        let in_fn_body = fn_body_brace_depth != -1;
                                        let mut contents = String::new();
                                        output.push_str("//~");
                                        cs.pos.byte_pos += 3;
                                        cs.pos.column += 3;
                                        let end;
                                        loop {
                                            match cs.peek() {
                                                Some(c @ ('A'..='Z' | 'a'..='z' | '_')) => {
                                                    output.push(c);

                                                    contents.push(c);
                                                    cs.next();
                                                }
                                                _ => {
                                                    end = cs.pos;
                                                    break;
                                                }
                                            }
                                        }
                                        directives.push(Box::new(GhostRange {
                                            in_fn_body,
                                            end_of_preceding_token: start_of_whitespace,
                                            start,
                                            end,
                                            contents,
                                            span: None,
                                            kind: GhostRangeKind::Regular,
                                            block_end: None,
                                            tag: None,
                                            block_end_tag: None,
                                        }));
                                        loop {
                                            match cs.peek() {
                                                None => {
                                                    break;
                                                }
                                                Some(c) => {
                                                    cs.next();
                                                    output.push(c);
                                                    if c == '\n' || c == '\r' {
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                    _ => {
                                        output.push_str("//");
                                        loop {
                                            match cs.peek() {
                                                None => {
                                                    break;
                                                }
                                                Some(c) => {
                                                    cs.next();
                                                    output.push(c);
                                                    if c == '\n' || c == '\r' {
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            Some('*') => {
                                let mut start_of_comment = cs.pos;
                                start_of_comment.byte_pos -= 1;
                                start_of_comment.column -= 1;
                                cs.next();
                                last_token_was_fn = old_last_token_was_fn;
                                inside_whitespace = true;
                                if !was_inside_whitespace {
                                    start_of_whitespace = cs.pos;
                                    start_of_whitespace.byte_pos -= 2;
                                    start_of_whitespace.column -= 2;
                                    ghost_range_seen_since_last_token = false;
                                }
                                let mut ghost_range = Box::new(GhostRange {
                                    in_fn_body: false,
                                    end_of_preceding_token: start_of_whitespace,
                                    start: SrcPos {
                                        line: -1,
                                        column: -1,
                                        byte_pos: 0,
                                    },
                                    end: SrcPos {
                                        line: -1,
                                        column: -1,
                                        byte_pos: 0,
                                    },
                                    contents: String::new(),
                                    span: None,
                                    kind: GhostRangeKind::Regular,
                                    block_end: None,
                                    tag: None,
                                    block_end_tag: None,
                                });
                                let mut is_ghost_range = false;
                                let is_ghost_cmd;
                                let mut is_generic_args = false;
                                match cs.peek() {
                                    Some('@') => {
                                        cs.next();
                                        cs.pos.column -= 3;
                                        cs.pos.byte_pos -= 3;
                                        is_ghost_range = true;
                                        ghost_range.in_fn_body = fn_body_brace_depth != -1;
                                        ghost_range.start = cs.pos;
                                        if ghost_range.in_fn_body {
                                            is_ghost_cmd = match cs.peek() {
                                                Some(':'|'~') => false,
                                                _ => true,
                                            };
                                            if is_ghost_cmd {
                                                if !read_only {
                                                    ghost_range.tag = Some(cs.pos.byte_pos);
                                                    if with_tags {
                                                        output.push_str(VF_GHOST_CMD_TAG);
                                                        cs.pos.byte_pos += VF_GHOST_CMD_TAG_LEN;
                                                    }
                                                }
                                            } else {
                                                is_generic_args = match cs.peek() {
                                                    Some(':') => true,
                                                    _ => false,
                                                };
                                            }
                                        } else if start_of_whitespace.byte_pos == 0 {
                                            if !read_only {
                                                output.push_str(VF_SYNTHETIC_FIRST_TOKENS);
                                                cs.pos.byte_pos += VF_SYNTHETIC_FIRST_TOKENS_LEN;
                                            }
                                        }
                                        output.push_str("/*@");
                                        ghost_range.contents.push_str("/*@");
                                        cs.pos.column += 3;
                                        cs.pos.byte_pos += 3;
                                    }
                                    _ => {
                                        output.push_str("/*");
                                    }
                                };
                                let mut nesting_depth = 0;
                                loop {
                                    match cs.peek() {
                                        None => {
                                            panic!("EOF inside multiline comment starting at {}:{}", start_of_comment.line, start_of_comment.column);
                                        }
                                        Some('*') => {
                                            cs.next();
                                            output.push('*');
                                            ghost_range.contents.push('*');
                                            match cs.peek() {
                                                None => {
                                                    panic!("EOF inside multiline comment starting at {}:{}", start_of_comment.line, start_of_comment.column);
                                                }
                                                Some('/') => {
                                                    cs.next();
                                                    output.push('/');
                                                    ghost_range.contents.push('/');
                                                    if nesting_depth == 0 {
                                                        break;
                                                    } else {
                                                        nesting_depth -= 1;
                                                    }
                                                }
                                                _ => {}
                                            }
                                        }
                                        Some('/') => {
                                            cs.next();
                                            output.push('/');
                                            ghost_range.contents.push('/');
                                            match cs.peek() {
                                                None => {
                                                    panic!("EOF inside multiline comment starting at {}:{}", start_of_comment.line, start_of_comment.column);
                                                }
                                                Some('*') => {
                                                    cs.next();
                                                    output.push('*');
                                                    ghost_range.contents.push('*');
                                                    nesting_depth += 1;
                                                }
                                                _ => {}
                                            }
                                        }
                                        Some(c) => {
                                            cs.next();
                                            output.push(c);
                                            ghost_range.contents.push(c);
                                        }
                                    }
                                }
                                if is_ghost_range {
                                    ghost_range.end = cs.pos;
                                    ghost_range.kind = if is_generic_args {
                                        GhostRangeKind::GenericArgs
                                    } else if ghost_range.contents == "/*@~mut@*/" {
                                            GhostRangeKind::Mut
                                    } else if fn_body_brace_depth != -1
                                        && start_of_whitespace.byte_pos
                                            == start_of_block.byte_pos + 1
                                        && !ghost_range_seen_since_last_token
                                    {
                                        ghost_range_kind_of_ghost_range_contents(
                                            ghost_range.contents.strip_prefix("/*@").unwrap(),
                                        )
                                    } else {
                                        GhostRangeKind::Regular
                                    };
                                    if ghost_range.kind == GhostRangeKind::BlockDecls || ghost_range.kind == GhostRangeKind::LoopSpec {
                                        open_blocks.push(OpenBlock {
                                            start_ghost_range_index: ghost_ranges.len(),
                                            brace_depth: brace_depth,
                                        });
                                    }
                                    ghost_ranges.push(ghost_range);
                                    ghost_range_seen_since_last_token = true;
                                }
                            }
                            _ => {
                                output.push('/');
                            }
                        }
                    }
                    '\'' => {
                        cs.next();
                        output.push('\'');
                        match cs.peek() {
                            None => {
                                panic!("EOF inside character literal");
                            }
                            Some('\\') => {
                                cs.next();
                                output.push('\\');
                                match cs.peek() {
                                    None => {
                                        panic!("EOF inside character literal");
                                    }
                                    Some(c) => {
                                        cs.next();
                                        output.push(c);
                                    }
                                }
                            }
                            Some(c) => {
                                cs.next();
                                output.push(c);
                            }
                        }
                        match cs.peek() {
                            Some('\'') => {
                                cs.next();
                                output.push('\'');
                            }
                            _ => {
                                inside_word = true;
                            } // Might be lifetime or loop label
                        }
                    }
                    '"' => {
                        cs.next();
                        output.push('"');
                        loop {
                            match cs.peek() {
                                None => {
                                    panic!("EOF inside string literal");
                                }
                                Some('"') => {
                                    cs.next();
                                    output.push('"');
                                    break;
                                }
                                Some('\\') => {
                                    cs.next();
                                    output.push('\\');
                                    match cs.peek() {
                                        None => {
                                            panic!("EOF inside string literal");
                                        }
                                        Some(c) => {
                                            cs.next();
                                            output.push(c);
                                        }
                                    }
                                }
                                Some(c) => {
                                    cs.next();
                                    output.push(c);
                                }
                            }
                        }
                    }
                    'r' => {
                        cs.next();
                        output.push('r');
                        inside_word = true;
                        let mut nb_hashes = 0;
                        'stringLoop: loop {
                            match cs.peek() {
                                Some('#') => {
                                    cs.next();
                                    output.push('#');
                                    inside_word = false;
                                    nb_hashes += 1;
                                }
                                Some('"') => {
                                    cs.next();
                                    output.push('"');
                                    inside_word = false;
                                    loop {
                                        match cs.peek() {
                                            None => {
                                                panic!("EOF inside string literal");
                                            }
                                            Some('"') => {
                                                cs.next();
                                                output.push('"');
                                                let mut nb_hashes_seen = 0;
                                                loop {
                                                    if nb_hashes_seen == nb_hashes {
                                                        break 'stringLoop;
                                                    }
                                                    match cs.peek() {
                                                        Some('#') => {
                                                            cs.next();
                                                            output.push('#');
                                                            nb_hashes_seen += 1;
                                                        }
                                                        _ => {
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                            Some(c) => {
                                                cs.next();
                                                output.push(c);
                                            }
                                        }
                                    }
                                }
                                _ => {
                                    next_block_is_fn_body |= old_last_token_was_fn;
                                    break;
                                }
                            }
                        }
                    }
                    'f' if !was_inside_word => {
                        cs.next();
                        output.push('f');
                        next_block_is_fn_body |= old_last_token_was_fn;
                        inside_word = true;
                        match cs.peek() {
                            Some('n') => {
                                cs.next();
                                output.push('n');
                                match cs.peek() {
                                    Some('A'..='Z' | 'a'..='z' | '_' | '0'..='9') => {}
                                    _ => {
                                        last_token_was_fn = true;
                                    }
                                }
                            }
                            _ => {}
                        }
                    }
                    c @ ('A'..='Z' | 'a'..='z' | '_') => {
                        loop {
                            if c == 'a' && !was_inside_word {
                                // Check for 'alloc(Layout::new::<T>()) as *mut T'
                                let byte_pos = cs.pos.byte_pos;
                                let rest = &input[cs.src_pos as usize..];
                                if rest.starts_with("alloc(Layout::new::<") {
                                    let rest = &rest["alloc(Layout::new::<".len()..];
                                    // Find out where the next newline is
                                    let eol = rest.find(&['\n', '\r'][..]).unwrap_or(rest.len());
                                    let rest_of_line = &rest[..eol];
                                    if let Some(pos) = rest_of_line.find(">()) as *mut ") {
                                        let type_expr = &rest_of_line[..pos];
                                        let after = &rest_of_line[pos + ">()) as *mut ".len()..];
                                        if after.starts_with(type_expr) {
                                            // We have a match!
                                            let src_len = "alloc(Layout::new::<".len() + type_expr.len() + ">()) as *mut ".len() + type_expr.len();
                                            for _ in 0..src_len {
                                                cs.next();
                                            }
                                            cs.pos.byte_pos -= src_len as u32;
                                            output.push_str("VeriFast_alloc ::  <");
                                            output.push_str(type_expr);
                                            output.push_str(">(");
                                            let output_len = "VeriFast_alloc ::  <".len() + type_expr.len() + ">()".len();
                                            cs.pos.byte_pos += output_len as u32;
                                            for _ in 0..src_len as i32 - output_len as i32 {
                                                output.push(' '); // Keep the output length the same for simplicity
                                                cs.pos.byte_pos += 1;
                                            }
                                            output.push(')');
                                            inside_word = false;
                                            break;
                                        }
                                    }
                                }
                            } else if c == 'd' && !was_inside_word {
                                // Check for 'dealloc(ptr as *mut u8, Layout::new::<T>())'
                                let rest = &input[cs.src_pos as usize..];
                                if rest.starts_with("dealloc(") {
                                    let byte_pos = cs.pos.byte_pos;
                                    let rest = &rest["dealloc(".len()..];
                                    // Find out where the next newline is
                                    let eol = rest.find(&['\n', '\r'][..]).unwrap_or(rest.len());
                                    let rest_of_line = &rest[..eol];
                                    if let Some(pos) = rest_of_line.find(" as *mut u8, Layout::new::<") {
                                        let ptr_expr = &rest_of_line[..pos];
                                        let after = &rest_of_line[pos + " as *mut u8, Layout::new::<".len()..];
                                        if let Some(end_pos) = after.find(">())") {
                                            let type_expr = &after[..end_pos];
                                            // We have a match!
                                            let src_len = "dealloc(".len() + ptr_expr.len() + " as *mut u8, Layout::new::<".len() + type_expr.len() + ">())".len();
                                            for _ in 0..src_len {
                                                cs.next();
                                            }
                                            output.push_str("VF_free(");
                                            output.push_str(ptr_expr);
                                            // " as *mut u8, Layout::new::<"
                                            // " as *mut u8 as *mut        "
                                            output.push_str(" as *mut u8 as *mut        ");
                                            output.push_str(type_expr);
                                            output.push_str("   )");
                                            inside_word = false;
                                            break;
                                        }
                                    }
                                }
                            }
                            cs.next();
                            output.push(c);
                            next_block_is_fn_body |= old_last_token_was_fn;
                            inside_word = true;
                            break;
                        }
                    }
                    '(' => {
                        cs.next();
                        output.push(c);
                    }
                    c @ (' ' | '\n' | '\r' | '\t') => {
                        inside_whitespace = true;
                        if !was_inside_whitespace {
                            start_of_whitespace = cs.pos;
                            ghost_range_seen_since_last_token = false;
                        }
                        cs.next();
                        output.push(c);
                        last_token_was_fn = old_last_token_was_fn;
                    }
                    c => {
                        cs.next();
                        output.push(c);
                        next_block_is_fn_body |= old_last_token_was_fn;
                    }
                }
            }
        }
    }
}
