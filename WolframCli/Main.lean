module
public import GenExpr.LeanEngine
public meta import GenExpr.LeanEngine
public import GenExpr.Frontend.Wolfram.Translate
public meta import GenExpr.Frontend.Wolfram.Translate

/-!
`lake exe wolfram2lean`: translate Wolfram Language statements into Lean propositions.

    lake exe wolfram2lean (--html-dir DIR | --tsv FILE | --expr EXPR [--id ID])
                          [--out DIR] [--check] [--jobs N] [--heartbeats N] [--limit N]
                          [--every K] [--per-file N] [--report FILE] [--quiet]
    lake exe wolfram2lean --check-catalogue [--jobs N]

* `--html-dir` reads the `Input Form` of every `functions.wolfram.com` page in `DIR`; `--tsv`
  reads `ID<TAB>InputForm` lines (for instance the statements the Rust front end parses).
* `--check` elaborates every statement with Lean against `import WolframFuncs` and drops the
  ones that do not elaborate within `--heartbeats` (Lean's default unless raised, in which case
  the written modules raise it too); `--jobs` elaborates in parallel. `--check-catalogue`
  elaborates every catalogue entry instead.
* `--out DIR` writes the statements as modules `DIR/C<cc>_<ff>/S<ss>_P<k>.lean` (namespace
  `Wolfram`), at most `--per-file` statements each, grouped by the first three components of the
  formula identifier.
* `--report FILE` writes `ID<TAB>status<TAB>detail` for every input; the summary groups the
  rejections by reason.
-/

open GenExpr GenExpr.Wolfram
public section

namespace WolframCli

/-- Lean's own default, so that a statement that passes `--check` also builds with `lake`. -/
def defaultHeartbeats : Nat := 200000

structure Opts where
  htmlDir : Option String := none
  tsv : Option String := none
  expr : Option String := none
  id : String := "expr"
  out : Option String := none
  check : Bool := false
  jobs : Nat := 1
  limit : Option Nat := none
  every : Nat := 1
  perFile : Nat := 200
  report : Option String := none
  quiet : Bool := false
  checkCatalogue : Bool := false
  /-- Heartbeat limit per statement, both when checking and in the written modules. -/
  heartbeats : Nat := defaultHeartbeats

def parseArgs : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--html-dir" :: d :: rest, o => parseArgs rest { o with htmlDir := some d }
  | "--tsv" :: f :: rest, o => parseArgs rest { o with tsv := some f }
  | "--expr" :: e :: rest, o => parseArgs rest { o with expr := some e }
  | "--id" :: i :: rest, o => parseArgs rest { o with id := i }
  | "--out" :: d :: rest, o => parseArgs rest { o with out := some d }
  | "--check" :: rest, o => parseArgs rest { o with check := true }
  | "--quiet" :: rest, o => parseArgs rest { o with quiet := true }
  | "--check-catalogue" :: rest, o => parseArgs rest { o with checkCatalogue := true }
  | "--report" :: f :: rest, o => parseArgs rest { o with report := some f }
  | flag :: v :: rest, o =>
    match v.toNat? with
    | none => .error s!"unknown argument '{flag}'"
    | some n =>
      match flag with
      | "--jobs" => parseArgs rest { o with jobs := max n 1 }
      | "--limit" => parseArgs rest { o with limit := some n }
      | "--every" => parseArgs rest { o with every := max n 1 }
      | "--per-file" => parseArgs rest { o with perFile := max n 1 }
      | "--heartbeats" => parseArgs rest { o with heartbeats := n }
      | _ => .error s!"unknown argument '{flag}'"
  | a :: _, _ => .error s!"unknown argument '{a}'"

/-! ## Reading the corpus -/

private def stripTags (s : String) : String := Id.run do
  let mut out := ""
  let mut inTag := false
  for c in s.toList do
    if c == '<' then inTag := true
    else if c == '>' && inTag then inTag := false
    else if !inTag then out := out.push c
  return out

private def unescape (s : String) : String :=
  [("&lt;", "<"), ("&gt;", ">"), ("&quot;", "\""), ("&#39;", "'"), ("&apos;", "'"),
    ("&nbsp;", " "), ("&amp;", "&")].foldl (fun acc (a, b) => acc.replace a b) s

private def collapseSpaces (s : String) : String :=
  " ".intercalate ((s.split (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r')).toList.map
    (·.toString) |>.filter (· != ""))

/-- The `Input Form` of a `functions.wolfram.com` formula page. -/
def extractInputForm (html : String) : Option String := do
  let afterLabel ← (html.splitOn "Input Form")[1]?
  let afterTag ← (afterLabel.splitOn "<p class='CitationInfo'>")[1]?
  let body ← (afterTag.splitOn "</p>")[0]?
  let s := collapseSpaces (unescape (stripTags body))
  if s.isEmpty then none else some s

def loadInputs (o : Opts) : IO (Array (String × String)) := do
  if let some e := o.expr then return #[(o.id, e)]
  if let some f := o.tsv then
    let lines := (← IO.FS.readFile f).splitOn "\n"
    return lines.toArray.filterMap fun l =>
      match l.splitOn "\t" with
      | id :: rest => if rest.isEmpty then none else some (id, "\t".intercalate rest)
      | [] => none
  if let some d := o.htmlDir then
    let entries ← System.FilePath.readDir d
    let paths := (entries.map (·.path)).qsort (fun a b => a.toString < b.toString)
    let mut out := #[]
    for p in paths do
      if let some s := extractInputForm (← IO.FS.readFile p) then
        out := out.push (p.fileName.getD p.toString, s)
    return out
  throw (IO.userError "one of --html-dir, --tsv or --expr is required")

/-! ## Checking with Lean -/

/-- Elaborate each declaration against `import WolframFuncs`; `none` when it elaborates. -/
def checkAll (decls : Array String) (jobs : Nat) (heartbeats := defaultHeartbeats) :
    IO (Array (Option String)) := do
  let session ← LeanEngine.Session.create
    { baseImports := #[funcsModule], maxHeartbeats := heartbeats }
  -- Importing once up front lets every worker share the environment.
  discard <| session.envFor #[]
  let chunk := (decls.size + jobs - 1) / jobs
  let mut tasks := #[]
  for j in [0:jobs] do
    let part := decls.extract (j * chunk) ((j + 1) * chunk)
    tasks := tasks.push (← IO.asTask (prio := .dedicated) do
      part.mapM fun d => do
        match ← session.elaborate #[] d with
        | .ok _ => pure none
        | .error e => pure (some e))
  let mut out := #[]
  for t in tasks do
    match ← IO.wait t with
    | .ok r => out := out ++ r
    | .error e => throw e
  return out

/-- Elaborate one declaration per catalogue entry, applying it to variables of its parameter
types, so that a renamed or retyped definition in `WolframFuncs` is caught. -/
def checkCatalogue (jobs : Nat) : IO UInt32 := do
  let entries := (LeanEngine.catalogueProbes catalogue.alts).foldl (fun acc (_, es) => acc ++ es) #[]
  let results ← checkAll (entries.map (·.2)) jobs
  let mut failed := 0
  for ((label, _), r) in entries.zip results do
    if let some e := r then
      failed := failed + 1
      IO.println s!"FAIL {label}\n  {e}"
  IO.println s!"{entries.size - failed} / {entries.size} catalogue entries elaborate"
  return if failed == 0 then 0 else 1

/-! ## Writing modules -/

/-- `07.23.03.0001.01` is grouped as `("C07_23", "S03")`. -/
private def groupOf (id : String) : String × String :=
  match id.splitOn "." with
  | a :: b :: c :: _ => (s!"C{a}_{b}", s!"S{c}")
  | _ => ("Misc", "S00")

private def pad (n : Nat) (w : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (w - s.length) '0') ++ s

def writeModules (dir : String) (perFile : Nat) (items : Array Translation)
    (heartbeats := defaultHeartbeats) : IO Nat := do
  let mut groups : Std.HashMap (String × String) (Array Translation) := {}
  for t in items do
    let g := groupOf t.id
    groups := groups.insert g ((groups.getD g #[]).push t)
  let mut files := 0
  for ((d, s), ts) in groups.toList do
    let base : System.FilePath := dir
    IO.FS.createDirAll (base / d)
    let nParts := (ts.size + perFile - 1) / perFile
    for p in [0:nParts] do
      let part := ts.extract (p * perFile) ((p + 1) * perFile)
      let body := "\n\n".intercalate (part.toList.map (·.decl))
      let options :=
        if heartbeats == defaultHeartbeats then "" else s!"set_option maxHeartbeats {heartbeats}\n\n"
      let header := s!"import {funcsModule}\n\n/-! Wolfram formulas `{(part[0]!).id}` … " ++
        s!"`{(part.back!).id}`, translated by `wolfram2lean`. -/\n\n{options}namespace Wolfram\n\n"
      IO.FS.writeFile (base / d / s!"{s}_P{pad (p + 1) 3}.lean")
        (header ++ body ++ "\n\nend Wolfram\n")
      files := files + 1
  return files

/-! ## Main -/

/-- The reason with numbers and names blanked, so that rejections group by kind. -/
private def reasonKey (r : String) : String :=
  let words := (r.splitOn " ").take 3
  " ".intercalate words

def run (o : Opts) : IO UInt32 := do
  let inputs ← loadInputs o
  let inputs := (inputs.toList.zipIdx.filter fun (_, i) => i % o.every == 0).map (·.1) |>.toArray
  let inputs := match o.limit with
    | some n => inputs.extract 0 n
    | none => inputs
  let t0 ← IO.monoMsNow
  let mut ok : Array Translation := #[]
  let mut status : Array (String × String × String) := #[]
  for (id, input) in inputs do
    match translate id input with
    | .ok t => ok := ok.push t
    | .error e => status := status.push (id, "rejected", e)
  let t1 ← IO.monoMsNow
  IO.eprintln s!"translated {ok.size} / {inputs.size} in {t1 - t0} ms"
  if o.check then
    let results ← checkAll (ok.map (·.decl)) o.jobs o.heartbeats
    let mut kept := #[]
    for (t, r) in ok.zip results do
      match r with
      | none => kept := kept.push t
      | some e => status := status.push (t.id, "elab-error", e)
    IO.eprintln s!"elaborated {kept.size} / {ok.size} in {(← IO.monoMsNow) - t1} ms"
    ok := kept
  for t in ok do status := status.push (t.id, "ok", "")
  if o.expr.isSome || !o.quiet && o.out.isNone && inputs.size ≤ 20 then
    for t in ok do IO.println (t.decl ++ "\n")
    for (id, s, d) in status do
      if s != "ok" then IO.println s!"{id}: {s}: {d}"
  if let some dir := o.out then
    let files ← writeModules dir o.perFile ok o.heartbeats
    IO.eprintln s!"wrote {ok.size} statement(s) to {files} module(s) under {dir}"
  if let some f := o.report then
    IO.FS.writeFile f ("\n".intercalate (status.toList.map fun (i, s, d) =>
      s!"{i}\t{s}\t{d.replace "\n" " "}") ++ "\n")
  -- Summary of rejections by kind.
  let mut counts : Std.HashMap String Nat := {}
  for (_, s, d) in status do
    if s != "ok" then
      let k := s!"{s}: {reasonKey d}"
      counts := counts.insert k (counts.getD k 0 + 1)
  let sorted := counts.toArray.qsort (fun a b => a.2 > b.2)
  for (k, n) in sorted.extract 0 25 do IO.eprintln s!"{n}\t{k}"
  return 0

end WolframCli

def main (args : List String) : IO UInt32 := do
  let code ← match WolframCli.parseArgs args {} with
    | .error e =>
      IO.eprintln e
      pure 2
    | .ok o => if o.checkCatalogue then WolframCli.checkCatalogue o.jobs else WolframCli.run o
  IO.Process.exit code.toUInt8
end
