include "Base.dfy"
include "Text.dfy"
include "Dates.dfy"

// The colours of a code block: which parts are comments, texts, numbers and
// words of the language. It is a simple reading that knows no grammar, and it
// never changes, drops or reorders any of the code.
module Highlight {
  import opened Base
  import opened Text
  import opened Dates

  datatype Kind = Usual | Comment | Quoted | Number | Word
  datatype Token = Token(kind: Kind, text: string)
  datatype Lang = Lang(line: seq<string>, block: Option<(string, string)>, quotes: string, words: seq<string>, anyCase: bool)

  function CWords(): seq<string> {
    ["abstract", "as", "assert", "async", "await", "bool", "boolean", "break", "byte", "case", "catch", "char", "class", "const", "continue", "default", "defer", "delete", "do", "double", "else", "ensures", "enum", "export", "extends", "extern", "false", "final", "finally", "float", "fn", "for", "from", "func", "function", "go", "goto", "if", "impl", "implements", "import", "in", "instanceof", "int", "interface", "invariant", "lemma", "let", "long", "match", "method", "mod", "module", "mut", "namespace", "new", "nil", "null", "of", "override", "package", "predicate", "private", "protected", "pub", "public", "requires", "return", "self", "short", "static", "string", "struct", "super", "switch", "template", "this", "throw", "throws", "trait", "true", "try", "type", "typedef", "typeof", "undefined", "unsigned", "use", "using", "val", "var", "virtual", "void", "while", "yield"]
  }
  function ScriptWords(): seq<string> {
    ["False", "None", "True", "and", "as", "assert", "async", "await", "begin", "break", "case", "class", "continue", "def", "del", "do", "done", "echo", "elif", "else", "elsif", "end", "esac", "except", "export", "false", "fi", "finally", "for", "from", "function", "global", "if", "import", "in", "is", "lambda", "local", "module", "nil", "nonlocal", "not", "null", "or", "pass", "raise", "require", "rescue", "return", "self", "then", "true", "try", "unless", "until", "while", "with", "yield"]
  }
  function SqlWords(): seq<string> {
    ["all", "alter", "and", "as", "asc", "between", "by", "case", "constraint", "create", "delete", "desc", "distinct", "drop", "else", "end", "exists", "foreign", "from", "full", "group", "having", "in", "index", "inner", "insert", "into", "is", "join", "key", "left", "like", "limit", "not", "null", "on", "or", "order", "outer", "primary", "references", "right", "select", "set", "table", "then", "union", "unique", "update", "values", "view", "when", "where", "with"]
  }

  function LangOf(name: string): Lang
  {
    if name in ["js", "javascript", "jsx", "ts", "typescript", "tsx", "java", "c", "c++", "cpp", "c#", "cs", "go", "rust", "rs", "swift", "kotlin", "kt", "php", "dart", "scala", "dafny"]
    then Lang(["//"], Some(("/*", "*/")), "\"'`", CWords(), false)
    else if name in ["python", "py", "ruby", "rb", "sh", "bash", "zsh", "shell", "yaml", "yml", "toml", "perl", "r", "make", "makefile", "docker", "dockerfile"]
    then Lang(["#"], None, "\"'`", ScriptWords(), false)
    else if name == "sql" then Lang(["--"], Some(("/*", "*/")), "\"'", SqlWords(), true)
    else if name in ["html", "xml", "svg"] then Lang([], Some(("<!--", "-->")), "\"", [], false)
    else if name in ["css", "scss", "less"] then Lang([], Some(("/*", "*/")), "\"'", [], false)
    else if name == "json" then Lang([], None, "\"", ["true", "false", "null"], false)
    else Lang([], None, "\"", [], false)
  }

  predicate InWord(c: char) { IsDigit(c) || 'a' <= c <= 'z' || 'A' <= c <= 'Z' || c == '_' }

  predicate Begins(s: string, i: nat, any: seq<string>)
  { |any| > 0 && (StartsAt(s, i, any[0]) || Begins(s, i, any[1..])) }

  function LineEnd(s: string, i: nat): (r: nat)
    requires i <= |s| ensures i <= r <= |s|
    decreases |s| - i
  { if i == |s| || s[i] == '\n' then i else LineEnd(s, i + 1) }

  function WordEnd(s: string, i: nat): (r: nat)
    requires i <= |s| ensures i <= r <= |s|
    decreases |s| - i
  { if i == |s| || !InWord(s[i]) then i else WordEnd(s, i + 1) }

  function NumberEnd(s: string, i: nat): (r: nat)
    requires i <= |s| ensures i <= r <= |s|
    decreases |s| - i
  { if i == |s| || !(InWord(s[i]) || s[i] == '.') then i else NumberEnd(s, i + 1) }

  // After the closing quote, or at the end of the line. A backquote goes on
  // over several lines.
  function QuoteEnd(s: string, i: nat, q: char): (r: nat)
    requires i <= |s| ensures i <= r <= |s|
    decreases |s| - i
  {
    if i == |s| || (s[i] == '\n' && q != '`') then i
    else if s[i] == q then i + 1
    else if s[i] == '\\' && i + 1 < |s| then QuoteEnd(s, i + 2, q)
    else QuoteEnd(s, i + 1, q)
  }

  function Low(s: string): string { seq(|s|, k requires 0 <= k < |s| => if 'A' <= s[k] <= 'Z' then Lower(s[k]) else s[k]) }

  // What begins at position i, and where it ends.
  function Scan(s: string, i: nat, g: Lang): (r: (Kind, nat))
    requires i < |s|
    ensures i < r.1 <= |s|
  {
    if Begins(s, i, g.line) then (Comment, Max(i + 1, LineEnd(s, i)))
    else if g.block.Some? && |g.block.value.0| > 0 && StartsAt(s, i, g.block.value.0) then
      var from := i + |g.block.value.0|;
      var e := FindStr(s, from, g.block.value.1);
      (Comment, if e + |g.block.value.1| <= |s| then e + |g.block.value.1| else |s|)
    else if s[i] in g.quotes then (Quoted, QuoteEnd(s, i + 1, s[i]))
    else if IsDigit(s[i]) then (Number, NumberEnd(s, i + 1))
    else if InWord(s[i]) then
      var e := WordEnd(s, i + 1);
      (if s[i..e] in g.words || (g.anyCase && Low(s[i..e]) in g.words) then Word else Usual, e)
    else (Usual, i + 1)
  }

  function Max(a: nat, b: nat): (r: nat) ensures r >= a && r >= b && (r == a || r == b) { if a > b then a else b }

  function Join(r: seq<Token>): string { if |r| == 0 then "" else r[0].text + Join(r[1..]) }

  lemma JoinAdd(a: seq<Token>, x: Token)
    ensures Join(a + [x]) == Join(a) + x.text
  {
    if |a| == 0 { assert a + [x] == [x]; assert [x][1..] == []; }
    else { assert (a + [x])[1..] == a[1..] + [x]; JoinAdd(a[1..], x); }
  }

  function Grown(acc: seq<Token>, x: Token): (r: seq<Token>)
    ensures Join(r) == Join(acc) + x.text
  {
    JoinAdd(acc, x);
    if x.text == "" then acc else acc + [x]
  }

  // The plain text from `from` up to i is not in `acc` yet.
  function Read(s: string, from: nat, i: nat, g: Lang, acc: seq<Token>): (r: seq<Token>)
    requires from <= i <= |s|
    ensures Join(r) == Join(acc) + s[from..]
    decreases |s| - i
  {
    if i == |s| then assert s[from..i] == s[from..]; Grown(acc, Token(Usual, s[from..i]))
    else
      var (kind, e) := Scan(s, i, g);
      if kind == Usual then Read(s, from, e, g, acc)
      else
        assert s[from..] == s[from..i] + s[i..e] + s[e..];
        Read(s, e, e, g, Grown(Grown(acc, Token(Usual, s[from..i])), Token(kind, s[i..e])))
  }

  function Tokens(s: string, lang: string): (r: seq<Token>)
    ensures Join(r) == s
  { Read(s, 0, 0, LangOf(Low(lang)), []) }
}
