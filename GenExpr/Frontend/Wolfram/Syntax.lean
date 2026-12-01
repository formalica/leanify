module
public import GenExpr.Types
public meta import GenExpr.Types

/-!
Wolfram Language `InputForm` syntax.

The input is parsed into `WExpr`, the Wolfram *full form*: every compound expression is
`head[args]`, as Mathematica itself represents it. Operators become their usual heads (`Plus`,
`Times`, `Power`, `Equal`, `And`, `Condition`, …) with two deliberate departures that keep the
surface shape, so that the Lean rendering reads like the input:

* `a - b`, `-a` and `a / b` are `Subtract`, `Minus` and `Divide` rather than `Plus`/`Times` with
  a `-1` factor or exponent;
* every comparison, chained or not, is `Inequality[e₀, op₁, e₁, op₂, e₂, …]`, so a chain such as
  `-1 < z < 0` is one node.

Named characters `\[Name]` are resolved here: Greek letters become Unicode identifiers (`\[Nu]`
is `ν`), mathematical constants become their symbols (`\[Pi]` is `Pi`) and operator characters
become operators (`\[Element]`). Precedences follow the Wolfram Language.
-/

namespace GenExpr.Wolfram
public section

/-- A Wolfram Language expression in full form. -/
inductive WExpr where
  /-- A non-negative integer literal; `-3` is `Minus[3]`. -/
  | int (value : Nat)
  /-- A decimal literal `whole.frac`. -/
  | real (whole frac : String)
  | sym (name : String)
  | str (value : String)
  /-- `head[args]`; the head is itself an expression, as in `Derivative[1][f]`. -/
  | app (head : WExpr) (args : Array WExpr)
deriving Repr, Inhabited, BEq

namespace WExpr

def call (head : String) (args : Array WExpr) : WExpr := .app (.sym head) args

/-- The name of the head, when it is a plain symbol. -/
def headName? : WExpr → Option String
  | .app (.sym h) _ => some h
  | _ => none

def args : WExpr → Array WExpr
  | .app _ xs => xs
  | _ => #[]

def isCall (e : WExpr) (h : String) : Bool := e.headName? == some h

def isSym (e : WExpr) (s : String) : Bool :=
  match e with
  | .sym n => n == s
  | _ => false

/-- Full form, as `FullForm` would print it. -/
partial def format : WExpr → String
  | .int v => toString v
  | .real w f => s!"{w}.{f}"
  | .sym n => n
  | .str s => "\"" ++ s ++ "\""
  | .app h xs => format h ++ "[" ++ String.intercalate ", " (xs.toList.map format) ++ "]"

instance : ToString WExpr := ⟨format⟩

/-- Every symbol in the expression, heads included. -/
partial def symbols : WExpr → Array String
  | .sym n => #[n]
  | .app h xs => xs.foldl (fun acc x => acc ++ symbols x) (symbols h)
  | _ => #[]

/-- Replace every occurrence of a subexpression satisfying `f`. -/
partial def replace (f : WExpr → Option WExpr) (e : WExpr) : WExpr :=
  match f e with
  | some r => r
  | none =>
    match e with
    | .app h xs => .app (replace f h) (xs.map (replace f))
    | x => x

end WExpr

/-! ## Lexer -/

inductive TokKind where
  | int | real | ident | str | op | eof
deriving DecidableEq, Repr, Inhabited, BEq

structure Tok where
  kind : TokKind
  /-- Identifier name, integer digits, the whole part of a decimal, string contents or operator. -/
  text : String
  /-- Fractional digits of a decimal. -/
  frac : String := ""
  /-- Char index in the input. -/
  pos : Nat
deriving Repr, Inhabited

/-- What a named character `\[Name]` stands for. -/
inductive Named where
  /-- Part of an identifier. -/
  | letter (s : String)
  /-- A whole symbol, such as a constant. -/
  | symbol (s : String)
  | op (s : String)

/-- Lean-friendly spelling of the Greek letters. `λ`, `Π` and `Σ` are Lean syntax, so they are
spelled out; `\[Pi]` is the constant rather than a letter. -/
private def greek : List (String × String) := [
  ("Alpha", "α"), ("Beta", "β"), ("Gamma", "γ"), ("Delta", "δ"), ("Epsilon", "ε"),
  ("CurlyEpsilon", "ϵ"), ("Zeta", "ζ"), ("Eta", "η"), ("Theta", "θ"), ("CurlyTheta", "ϑ"),
  ("Iota", "ι"), ("Kappa", "κ"), ("CurlyKappa", "ϰ"), ("Lambda", "lambda"), ("Mu", "μ"),
  ("Nu", "ν"), ("Xi", "ξ"), ("Omicron", "ο"), ("Rho", "ρ"), ("CurlyRho", "ϱ"), ("Sigma", "σ"),
  ("FinalSigma", "ς"), ("Tau", "τ"), ("Upsilon", "υ"), ("Phi", "φ"), ("CurlyPhi", "ϕ"),
  ("Chi", "χ"), ("Psi", "ψ"), ("Omega", "ω"), ("CurlyPi", "ϖ"),
  ("CapitalGamma", "Γ"), ("CapitalDelta", "Δ"), ("CapitalTheta", "Θ"), ("CapitalLambda", "Λ"),
  ("CapitalXi", "Ξ"), ("CapitalPi", "capitalPi"), ("CapitalSigma", "capitalSigma"),
  ("CapitalUpsilon", "Υ"), ("CapitalPhi", "Φ"), ("CapitalChi", "Χ"), ("CapitalPsi", "Ψ"),
  ("CapitalOmega", "Ω"), ("CapitalAlpha", "Α"), ("CapitalBeta", "Β"), ("CapitalEpsilon", "Ε"),
  ("CapitalZeta", "Ζ"), ("CapitalEta", "Η"), ("CapitalIota", "Ι"), ("CapitalKappa", "Κ"),
  ("CapitalMu", "Μ"), ("CapitalNu", "Ν"), ("CapitalOmicron", "Ο"), ("CapitalRho", "Ρ"),
  ("CapitalTau", "Τ")]

private def namedOps : List (String × String) := [
  ("Element", "∈"), ("NotElement", "∉"), ("Equal", "=="), ("LongEqual", "=="),
  ("NotEqual", "!="), ("LessEqual", "<="), ("GreaterEqual", ">="), ("Rule", "->"),
  ("RightArrow", "->"), ("LongRightArrow", "->"), ("And", "&&"), ("Or", "||"), ("Not", "!"),
  ("Times", "*"), ("Divide", "/"), ("Minus", "-")]

private def namedSymbols : List (String × String) := [
  ("Pi", "Pi"), ("Infinity", "Infinity"), ("ExponentialE", "E"), ("ImaginaryI", "I"),
  ("ImaginaryJ", "I"), ("Degree", "Degree"), ("DoubleStruckCapitalR", "Reals"),
  ("DoubleStruckCapitalZ", "Integers"), ("DoubleStruckCapitalQ", "Rationals"),
  ("DoubleStruckCapitalC", "Complexes"), ("DoubleStruckCapitalP", "Primes")]

private def named (name : String) : Option Named :=
  match (greek.lookup name, namedOps.lookup name, namedSymbols.lookup name) with
  | (some g, _, _) => some (.letter g)
  | (_, some o, _) => some (.op o)
  | (_, _, some s) => some (.symbol s)
  | _ =>
    -- Script, Gothic and double-struck letters keep an ASCII spelling: `\[ScriptL]` is `scriptL`.
    if ["Script", "Gothic", "DoubleStruck"].any (fun p : String => name.startsWith p) then
      some (.letter (String.ofList ((name.toList.headD 'x').toLower :: name.toList.drop 1)))
    else none

/-- Operators, longest first so that `==` is not read as two `=`. -/
private def operators : List String := [
  "===", "=!=", "//.", "/;", "/.", "/@", "//", "->", ":>", ":=", "==", "!=", "<=", ">=", "&&",
  "||", "!!", "@@", "*^", ";;", "..", "<>", "++", "--",
  "+", "-", "*", "/", "^", "!", "<", ">", "=", "(", ")", "[", "]", "{", "}", ",", "&", "#",
  "'", ";", "@", "|", "?", ":", ".", "~", "%", "$"]

private def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def startsWithAt (cs : Array Char) (i : Nat) (s : String) : Bool :=
  (s.toList.zipIdx.all fun (c, k) => cs[i + k]? == some c)

/-- Reads `\[Name]` at `i`, returning the name and the index after `]`. -/
private def readNamed (cs : Array Char) (i : Nat) : Option (String × Nat) := Id.run do
  if !(cs[i]? == some '\\' && cs[i + 1]? == some '[') then return none
  let mut j := i + 2
  let mut name := ""
  for _ in [0:cs.size] do
    match cs[j]? with
    | some ']' => return some (name, j + 1)
    | some c =>
      if !c.isAlpha then return none
      name := name.push c
      j := j + 1
    | none => return none
  return none

def tokenize (input : String) : Except String (Array Tok) := do
  let cs := input.toList.toArray
  let n := cs.size
  let mut out : Array Tok := #[]
  let mut i := 0
  for _ in [0:n + 1] do
    if i ≥ n then break
    let c := cs[i]!
    if isSpace c then
      i := i + 1
      continue
    -- A backslash-newline or backslash-space is a line continuation.
    if c == '\\' && (cs[i + 1]?.any isSpace) then
      i := i + 2
      continue
    if c.isDigit || (c == '.' && (cs[i + 1]?.any Char.isDigit)) then
      let start := i
      let mut whole := ""
      while i < n && cs[i]!.isDigit do
        whole := whole.push cs[i]!
        i := i + 1
      if cs[i]? == some '.' && !(cs[i + 1]? == some '.') then
        i := i + 1
        let mut frac := ""
        while i < n && cs[i]!.isDigit do
          frac := frac.push cs[i]!
          i := i + 1
        out := out.push { kind := .real, text := if whole.isEmpty then "0" else whole,
                          frac := if frac.isEmpty then "0" else frac, pos := start }
      else
        out := out.push { kind := .int, text := whole, pos := start }
      continue
    -- An identifier: letters, digits, `$` and letter-like named characters.
    let isLetterStart := c.isAlpha || c == '$' ||
      (match readNamed cs i with
       | some (nm, _) => match named nm with | some (.letter _) => true | _ => false
       | none => false)
    if isLetterStart then
      let start := i
      let mut name := ""
      for _ in [0:n] do
        if i ≥ n then break
        let d := cs[i]!
        if d.isAlphanum || d == '$' then
          name := name.push d
          i := i + 1
        else
          match readNamed cs i with
          | some (nm, j) =>
            match named nm with
            | some (.letter s) =>
              name := name ++ s
              i := j
            | _ => break
          | none => break
      out := out.push { kind := .ident, text := name, pos := start }
      continue
    if c == '\\' then
      match readNamed cs i with
      | some (nm, j) =>
        let tok : Tok ← match named nm with
          | some (.symbol s) => pure { kind := .ident, text := s, pos := i }
          | some (.op o) => pure { kind := .op, text := o, pos := i }
          | _ => throw s!"unsupported named character \\[{nm}]"
        out := out.push tok
        i := j
        continue
      | none => throw s!"stray backslash at {i}"
    if c == '"' then
      let start := i
      i := i + 1
      let mut s := ""
      while i < n && cs[i]! != '"' do
        s := s.push cs[i]!
        i := i + 1
      if i ≥ n then throw "unterminated string"
      i := i + 1
      out := out.push { kind := .str, text := s, pos := start }
      continue
    match operators.find? (startsWithAt cs i) with
    | some op =>
      out := out.push { kind := .op, text := op, pos := i }
      i := i + op.length
    | none => throw s!"unexpected character '{c}' at {i}"
  return out.push { kind := .eof, text := "", pos := n }

/-! ## Parser

Precedences, loosest first, as in the Wolfram Language: `/;` (Condition), `&` (Function), `->`
(Rule), `||`, `&&`, `!` (Not), `∈` (Element), comparisons, `+ -`, `* /` and juxtaposition, unary
`-`, `^` (right associative), postfix `!` `!!` `'` and application `f[…]`. -/

private structure PState where
  toks : Array Tok
  pos : Nat := 0

private abbrev P := StateT PState (Except String)

private def peek : P Tok := do
  let s ← get
  return s.toks[s.pos]?.getD { kind := .eof, text := "", pos := 0 }

private def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

private def isOp (t : Tok) (o : String) : Bool := t.kind == .op && t.text == o

private def expectOp (o : String) : P Unit := do
  let t ← peek
  if isOp t o then advance else throw s!"expected '{o}' at {t.pos}, found '{t.text}'"

private def cmpHead : String → Option String
  | "==" => some "Equal" | "!=" => some "Unequal" | "<" => some "Less"
  | "<=" => some "LessEqual" | ">" => some "Greater" | ">=" => some "GreaterEqual"
  | _ => none

/-- Tokens that can start an operand, so that their adjacency means multiplication. -/
private def startsOperand (t : Tok) : Bool :=
  match t.kind with
  | .int | .real | .ident | .str => true
  | .op => t.text == "(" || t.text == "{" || t.text == "#"
  | .eof => false

private def flatten (head : String) (l r : WExpr) : WExpr :=
  match l with
  | .app (.sym h) xs => if h == head then .call head (xs.push r) else .call head #[l, r]
  | _ => .call head #[l, r]

mutual

/-- `expr /; cond`, the loosest construct. -/
private partial def pCondition : P WExpr := do
  let e ← pFunction
  if isOp (← peek) "/;" then
    advance
    let c ← pFunction
    return .call "Condition" #[e, c]
  return e

private partial def pFunction : P WExpr := do
  let mut e ← pRule
  while isOp (← peek) "&" do
    advance
    e := .call "Function" #[e]
  return e

private partial def pRule : P WExpr := do
  let l ← pOr
  let t ← peek
  if isOp t "->" || isOp t ":>" then
    advance
    let r ← pRule
    return .call (if t.text == "->" then "Rule" else "RuleDelayed") #[l, r]
  return l

private partial def pOr : P WExpr := do
  let mut e ← pAnd
  while isOp (← peek) "||" do
    advance
    e := flatten "Or" e (← pAnd)
  return e

private partial def pAnd : P WExpr := do
  let mut e ← pNot
  while isOp (← peek) "&&" do
    advance
    e := flatten "And" e (← pNot)
  return e

private partial def pNot : P WExpr := do
  if isOp (← peek) "!" then
    advance
    return .call "Not" #[← pNot]
  pElement

private partial def pElement : P WExpr := do
  let e ← pCompare
  let t ← peek
  if isOp t "∈" || isOp t "∉" then
    advance
    let s ← pCompare
    return .call (if t.text == "∈" then "Element" else "NotElement") #[e, s]
  return e

private partial def pCompare : P WExpr := do
  let first ← pSum
  let mut items : Array WExpr := #[first]
  repeat
    let t ← peek
    match (if t.kind == .op then cmpHead t.text else none) with
    | some h =>
      advance
      items := items.push (.sym h) |>.push (← pSum)
    | none => break
  if items.size == 1 then return first
  return .call "Inequality" items

private partial def pSum : P WExpr := do
  let mut e ← pTerm
  repeat
    let t ← peek
    if isOp t "+" then
      advance
      e := flatten "Plus" e (← pTerm)
    else if isOp t "-" then
      advance
      e := .call "Subtract" #[e, ← pTerm]
    else break
  return e

private partial def pTerm : P WExpr := do
  let mut e ← pUnary
  repeat
    let t ← peek
    if isOp t "*" then
      advance
      e := flatten "Times" e (← pUnary)
    else if isOp t "/" then
      advance
      e := .call "Divide" #[e, ← pUnary]
    else if startsOperand t then
      e := flatten "Times" e (← pPower)
    else break
  return e

private partial def pUnary : P WExpr := do
  let t ← peek
  if isOp t "-" then
    advance
    return .call "Minus" #[← pUnary]
  if isOp t "+" then
    advance
    return ← pUnary
  pPower

private partial def pPower : P WExpr := do
  let base ← pPostfix
  if isOp (← peek) "^" then
    advance
    return .call "Power" #[base, ← pExponent]
  return base

private partial def pExponent : P WExpr := do
  let t ← peek
  if isOp t "-" then
    advance
    return .call "Minus" #[← pExponent]
  if isOp t "+" then
    advance
    return ← pExponent
  pPower

private partial def pArgs (close : String) : P (Array WExpr) := do
  if isOp (← peek) close then
    advance
    return #[]
  let mut args : Array WExpr := #[]
  repeat
    args := args.push (← pCondition)
    let t ← peek
    if isOp t "," then advance
    else if isOp t close then
      advance
      break
    else throw s!"expected ',' or '{close}' at {t.pos}, found '{t.text}'"
  return args

private partial def pPostfix : P WExpr := do
  let mut e ← pPrimary
  repeat
    let t ← peek
    if isOp t "[" then
      advance
      e := .app e (← pArgs "]")
    else if isOp t "!!" then
      advance
      e := .call "Factorial2" #[e]
    else if isOp t "!" then
      advance
      e := .call "Factorial" #[e]
    else if isOp t "'" then
      let mut k := 0
      while isOp (← peek) "'" do
        advance
        k := k + 1
      e := .app (.call "Derivative" #[.int k]) #[e]
    else break
  return e

private partial def pPrimary : P WExpr := do
  let t ← peek
  match t.kind with
  | .int =>
    advance
    return .int t.text.toNat!
  | .real =>
    advance
    return .real t.text t.frac
  | .ident =>
    advance
    return .sym t.text
  | .str =>
    advance
    return .str t.text
  | .op =>
    if t.text == "(" then
      advance
      let e ← pCondition
      expectOp ")"
      return e
    if t.text == "{" then
      advance
      return .call "List" (← pArgs "}")
    if t.text == "#" then
      advance
      let n ← peek
      if n.kind == .int then
        advance
        return .call "Slot" #[.int n.text.toNat!]
      return .call "Slot" #[.int 1]
    throw s!"unexpected '{t.text}' at {t.pos}"
  | .eof => throw "unexpected end of input"

end

/-- Parse a complete `InputForm` expression. -/
def parse (input : String) : Except String WExpr := do
  let toks ← tokenize input
  let (e, st) ← pCondition.run { toks }
  match st.toks[st.pos]? with
  | some t => if t.kind == .eof then return e else throw s!"unexpected '{t.text}' at {t.pos}"
  | none => return e

end
end GenExpr.Wolfram
