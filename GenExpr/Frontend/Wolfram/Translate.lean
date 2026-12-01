module
public import GenExpr.Statement
public meta import GenExpr.Statement
public import GenExpr.Frontend.Wolfram.Syntax
public meta import GenExpr.Frontend.Wolfram.Syntax
public import GenExpr.Frontend.Wolfram.Catalogue
public meta import GenExpr.Frontend.Wolfram.Catalogue

/-!
Translation of a Wolfram Language statement into a Lean proposition.

A formula `lhs == rhs /; cond` becomes `∀ vars, hyps → lhs = rhs`:

* the condition is split into its top-level conjuncts. `Element[x, Integers]` and the like
  *declare* the type of `x` rather than becoming a hypothesis, and an integer with a
  non-negative lower bound (`n >= 0`, `n > 0`) is a natural number — the bound is kept only when
  it says more than `n : ℕ` does. A conjunct `w[z] == expr` with an unknown head defines `w`,
  and is substituted into the rest of the statement;
* every other variable is as general as the statement allows (`GenExpr.typeStatement`), which in
  practice means complex unless a function forces otherwise;
* `D[f, z]` is `deriv (fun z => f) z` and `Integrate[f, z] == F` is `deriv (fun z => F) z = f`;
  each derivative adds the hypothesis that the differentiated function is analytic at the point,
  the side condition under which Wolfram's symbolic derivative means the analytic one.
  `Wronskian[f₁, …, fₙ, z]` is expanded into its determinant of derivatives;
* `Sum` and `Product` become `∑`/`∏` over a `Finset`, or `∑'`/`∏'` when unbounded; a definite
  `Integrate[f, {t, a, b}]` over real bounds becomes `∫ t in a..b, f` (or over `Set.Ioi a`,
  `Set.Iio b`, `ℝ` for infinite bounds).

Anything outside this fragment — limits, contour integrals, `Root`, pure functions, symbols such
as `Infinity` used as values, unknown built-in heads — is rejected with a reason.
-/

namespace GenExpr.Wolfram
public section

/-! ## Names -/

private def leanKeywords : List String := [
  "fun", "at", "by", "do", "from", "have", "if", "in", "let", "match", "show", "then", "else",
  "with", "where", "open", "end", "import", "theorem", "lemma", "def", "instance", "structure",
  "class", "inductive", "namespace", "section", "variable", "universe", "mut", "return", "for",
  "unless", "try", "catch", "finally", "break", "continue", "deriving", "extends", "local",
  "private", "protected", "partial", "sorry", "calc", "suffices", "obtain", "this", "Type", "Prop",
  "Sort", "abbrev", "axiom", "example", "opaque", "macro", "syntax", "notation", "set_option",
  "attribute", "termination_by", "decreasing_by", "nomatch", "nofun", "forall", "exists"]

/-- Unqualified globals the rendered terms use; a variable of that name would shadow them. -/
private def renderedGlobals : List String := [
  "max", "min", "bernoulli", "riemannZeta", "ascPochhammer", "starRingEnd", "deriv",
  "iteratedDeriv", "AnalyticAt", "Finset", "Real", "Complex", "Nat", "Int", "Polynomial",
  "Multiset", "List", "True", "Real'", "Complex'", "Nat'", "Int'"]

/-- A Lean identifier for a Wolfram symbol. -/
def leanName (n : String) : String :=
  if leanKeywords.contains n then "«" ++ n ++ "»"
  else if renderedGlobals.contains n then n ++ "'"
  else n

private def subscriptDigit (c : Char) : Char :=
  Char.ofNat (c.toNat - '0'.toNat + 0x2080)

/-- `Subscript[z, 0]` is the variable `z₀`; several or negative indices are spelled out. -/
private def subscriptName (base : String) (idx : List Int) : String :=
  match idx with
  | [i] => if i ≥ 0 then base ++ String.ofList ((toString i).toList.map subscriptDigit)
           else base ++ "_m" ++ toString (-i)
  | _ => base ++ String.join (idx.map fun i => "_" ++ (if i < 0 then s!"m{-i}" else toString i))

private def intLitW? : WExpr → Option Int
  | .int v => some v
  | .app (.sym "Minus") #[.int v] => some (-(v : Int))
  | _ => none

/-- Symbols that are Wolfram built-ins rather than variables: capitalised and longer than one
letter, and not a catalogue constant. -/
private def isBuiltinSymbol (n : String) : Bool :=
  n.length > 1 && (n.toList.headD 'a').isUpper && !isKnown n

/-- Whether `head[…]` may be read as a function variable: unknown, and not a built-in name. -/
private def isFunVarHead (h : String) : Bool := !isKnown h && !isBuiltinSymbol h

/-- `Subscript[x, 1]` becomes the symbol `x₁`; `Subscript[a, k]` with a symbolic index becomes
the call `a[k]` of a function variable. -/
partial def normalizeSubscripts (e : WExpr) : WExpr :=
  e.replace fun
    | .app (.sym "Subscript") args =>
      match (args[0]? : Option WExpr) with
      | some (.sym base) =>
        let rest := args.extract 1 args.size
        let idx := rest.toList.filterMap intLitW?
        if idx.length == rest.size && !rest.isEmpty then some (.sym (subscriptName base idx))
        else some (.app (.sym base) (rest.map normalizeSubscripts))
      | _ => none
    | _ => none

/-! ## Lowering to the shared syntax tree -/

private def foldBin (op : BinOp) (xs : Array Ast) : Ast :=
  xs[1:].foldl (fun acc x => .bin op acc x {}) xs[0]!

/-- Every permutation of `xs`, each with its sign. -/
private partial def permutations : List Nat → List (List Nat × Bool)
  | [] => [([], true)]
  | xs => xs.zipIdx.flatMap fun (x, i) =>
    (permutations (xs.eraseIdx i)).map fun (p, s) => (x :: p, if i % 2 == 0 then s else !s)

/-- `Wronskian[{f₁, …, fₙ}, z]`: the determinant whose `i`-th row holds the `i`-th derivatives,
expanded by the Leibniz formula. -/
private def wronskian (fs : Array Ast) (z : String) : Except String Ast := do
  let n := fs.size
  let entry (i j : Nat) : Ast :=
    if i == 0 then fs[j]!
    else .deriv z (if i == 1 then none else some (.num i {})) fs[j]! {}
  let terms := (permutations (List.range n)).map fun (p, s) =>
    (foldBin .mul (p.toArray.mapIdx fun i j => entry i j), s)
  match terms with
  | [] => throw "empty Wronskian"
  | (t, s) :: rest =>
    let first := if s then t else .un .neg t {}
    return rest.foldl (fun acc (t, s) => .bin (if s then .add else .sub) acc t {}) first

private def relOpOf : String → Option RelOp
  | "Equal" => some .eq | "Unequal" => some .ne | "Less" => some .lt
  | "LessEqual" => some .le | "Greater" => some .gt | "GreaterEqual" => some .ge
  | _ => none

/-- `n - 1` as an upper bound: the bound `n`, exclusive. -/
private def strictBound? : WExpr → Option WExpr
  | .app (.sym "Subtract") #[x, .int 1] => some x
  | .app (.sym "Plus") #[x, .app (.sym "Minus") #[.int 1]] => some x
  | .app (.sym "Plus") #[.app (.sym "Minus") #[.int 1], x] => some x
  | _ => none

private def iterVar : WExpr → Except String String
  | .sym v => if isKnown v || isBuiltinSymbol v then throw s!"bad iterator variable {v}"
              else pure (leanName v)
  | e => throw s!"unsupported iterator variable {e}"

mutual

partial def lower : WExpr → Except String Ast
  | .int v => pure (.num v {})
  | .real w f => pure (.dec w f {})
  | .str s => throw s!"unsupported string \"{s}\""
  | .sym n =>
    if isBuiltinSymbol n then throw s!"unsupported symbol {n}" else pure (.ident (leanName n) {})
  | e@(.app (.sym h) args) => lowerCall e h args
  | e => throw s!"unsupported head in {e}"

partial def lowerCall (e : WExpr) (h : String) (args : Array WExpr) : Except String Ast := do
  match h, args with
  | "Plus", _ => return foldBin .add (← args.mapM lower)
  | "Times", _ => return foldBin .mul (← args.mapM lower)
  | "Subtract", #[a, b] => return .bin .sub (← lower a) (← lower b) {}
  | "Divide", #[a, b] => return .bin .div (← lower a) (← lower b) {}
  | "Minus", #[a] => return .un .neg (← lower a) {}
  | "Power", #[.sym "E", x] => return .app "Exp" #[← lower x] {}
  | "Power", #[a, b] => return .bin .pow (← lower a) (← lower b) {}
  | "List", _ => return .list (← args.mapM lower) {}
  | "Sum", _ => lowerIterated .sum args
  | "Product", _ => lowerIterated .prod args
  | "Integrate", #[_, .app (.sym "List") #[_, _, _]] => lowerIterated .integral args
  | "Wronskian", _ =>
    let (fs, z) := match args with
      | #[.app (.sym "List") fs, z] => (fs, z)
      | _ => (args.pop, args.back!)
    if fs.size < 2 || fs.size > 4 then throw "unsupported Wronskian size"
    wronskian (← fs.mapM lower) (← iterVar z)
  | "ClebschGordan", _ | "ThreeJSymbol", _ | "SixJSymbol", _ =>
    let flat := args.foldl (fun acc a => acc ++ match a with
      | .app (.sym "List") xs => xs
      | x => #[x]) #[]
    return .app h (← flat.mapM lower) {}
  | "D", _ =>
    if args.size < 2 then throw "D needs a variable"
    let mut acc ← lower args[0]!
    for spec in args.extract 1 args.size do
      match spec with
      | .app (.sym "List") #[v, n] => acc := .deriv (← iterVar v) (some (← lower n)) acc {}
      | .app (.sym "List") #[v] => acc := .deriv (← iterVar v) none acc {}
      | v => acc := .deriv (← iterVar v) none acc {}
    return acc
  | "MeijerG", #[.app (.sym "List") #[a1, a2], .app (.sym "List") #[b1, b2], z] =>
    return .app "MeijerG" (← #[a1, a2, b1, b2, z].mapM lower) {}
  | "MeijerG", #[.app (.sym "List") #[a1, a2], .app (.sym "List") #[b1, b2], z, r] =>
    return .app "MeijerG" (← #[a1, a2, b1, b2, z, r].mapM lower) {}
  | "LegendreP", #[a, b, .int 2, z] => return .app "LegendreP" (← #[a, b, z].mapM lower) {}
  | "LegendreP", #[a, b, .int 3, z] => return .app "LegendreP3" (← #[a, b, z].mapM lower) {}
  | "LegendreQ", #[a, b, .int 2, z] => return .app "LegendreQ" (← #[a, b, z].mapM lower) {}
  | "LegendreQ", #[a, b, .int 3, z] => return .app "LegendreQ3" (← #[a, b, z].mapM lower) {}
  | _, _ =>
    if ["WeierstrassP", "WeierstrassPPrime", "WeierstrassSigma", "WeierstrassZeta",
        "InverseWeierstrassP"].contains h then
      match args with
      | #[z, .app (.sym "List") #[g2, g3]] => return .app h (← #[z, g2, g3].mapM lower) {}
      | _ => throw s!"unsupported form of {h}"
    if isKnown h || isFunVarHead h then
      return .app (if isKnown h then h else leanName h) (← args.mapM lower) {}
    throw s!"unsupported function {h} in {e}"

/-- `Sum[body, {k, lo, hi}, …]`; the first iterator is the outermost. -/
partial def lowerIterated (kind : AggKind) (args : Array WExpr) : Except String Ast := do
  if args.size < 2 then throw s!"{kind} without an iterator"
  let mut acc ← lower args[0]!
  for it in (args.extract 1 args.size).reverse do
    let (v, lo, hi, strict) ← match it with
      | .app (.sym "List") #[v, hi] => pure (v, some (WExpr.int 1), some hi, false)
      | .app (.sym "List") #[v, lo, hi] => pure (v, some lo, some hi, false)
      | _ => throw s!"unsupported iterator {it}"
    let v ← iterVar v
    let integral := kind == .integral
    let (lo, hi, strict) :=
      match lo, hi with
      | some (.app (.sym "Minus") #[.sym "Infinity"]), some (.sym "Infinity") =>
        (none, none, strict)
      | some (.app (.sym "Minus") #[.sym "Infinity"]), some h =>
        if integral then (none, some h, strict) else (lo, some h, strict)
      | lo, some (.sym "Infinity") => (lo, none, strict)
      | lo, some h =>
        match (if integral then none else strictBound? h) with
        | some x => (lo, some x, true)
        | none => (lo, some h, strict)
      | lo, none => (lo, none, strict)
    let lo ← lo.mapM lower
    let hi ← hi.mapM lower
    acc := .agg kind v lo hi false strict none acc {}
  return acc

end

/-- A statement-level condition. -/
partial def lowerProp (e : WExpr) : Except String Ast := do
  match e with
  | .app (.sym "And") xs => return .logic .and (← xs.mapM lowerProp) {}
  | .app (.sym "Or") xs => return .logic .or (← xs.mapM lowerProp) {}
  | .app (.sym "Not") #[x] => return .logic .not #[← lowerProp x] {}
  | .app (.sym "Implies") #[a, b] => return .logic .implies #[← lowerProp a, ← lowerProp b] {}
  | .app (.sym "Inequality") xs =>
    if xs.size < 3 || xs.size % 2 == 0 then throw "malformed comparison"
    let mut rest : Array (RelOp × Ast) := #[]
    for i in [0:(xs.size - 1) / 2] do
      let op ← match xs[2 * i + 1]! with
        | .sym s => match relOpOf s with
          | some r => pure r
          | none => throw s!"unsupported comparison {s}"
        | o => throw s!"unsupported comparison {o}"
      rest := rest.push (op, ← lower xs[2 * i + 2]!)
    return .rel (← lower xs[0]!) rest {}
  | .app (.sym "Element") #[x, .sym s] =>
    let some dom := NumSet.ofString? s | throw s!"unsupported domain {s}"
    match x with
    | .app (.sym "List") ys => return .logic .and (← ys.mapM fun y => do pure (.elem (← lower y) dom {})) {}
    | _ => return .elem (← lower x) dom {}
  | .app (.sym "NotElement") #[x, s] => return .logic .not #[← lowerProp (.call "Element" #[x, s])] {}
  | .app (.sym "IntervalMemberQ") #[.app (.sym "Interval") #[.app (.sym "List") #[a, b]], z] =>
    let z' ← lower z
    let mut parts : Array Ast := #[]
    if !(a matches .app (.sym "Minus") #[.sym "Infinity"]) then
      parts := parts.push (.rel (← lower a) #[(.le, z')] {})
    if !(b matches .sym "Infinity") then
      parts := parts.push (.rel z' #[(.le, ← lower b)] {})
    if parts.isEmpty then throw "unbounded interval"
    return if parts.size == 1 then parts[0]! else .logic .and parts {}
  | _ => throw s!"unsupported condition {e}"

/-! ## Statement assembly -/

private def conjuncts : WExpr → Array WExpr
  | .app (.sym "And") xs => xs.foldl (fun acc x => acc ++ conjuncts x) #[]
  | e => #[e]

/-- `w[z] == expr` with an unknown head and distinct symbols as arguments, where `expr` does not
mention `w`: a definition of `w`. -/
private def definition? (e : WExpr) : Option (String × Array String × WExpr) :=
  match e with
  | .app (.sym "Inequality") #[.app (.sym w) args, .sym "Equal", rhs] =>
    let params := args.filterMap fun | .sym s => some s | _ => none
    if isFunVarHead w && params.size == args.size && !args.isEmpty &&
        params.toList.eraseDups.length == params.size && !(rhs.symbols.contains w) then
      some (w, params, rhs)
    else none
  | _ => none

private partial def substSyms (m : List (String × WExpr)) : WExpr → WExpr
  | .sym s => (m.lookup s).getD (.sym s)
  | .app h xs => .app (match h with | .sym _ => h | _ => substSyms m h) (xs.map (substSyms m))
  | e => e

/-- Replace every call `w[a…]` by the definition's right-hand side at `a…`. -/
private def expand (w : String) (params : Array String) (rhs : WExpr) (e : WExpr) : WExpr :=
  e.replace fun
    | .app (.sym h) xs =>
      if h == w && xs.size == params.size then
        some (substSyms (params.toList.zip xs.toList) rhs)
      else none
    | _ => none

/-- `x ≥ c` or `x > c` for a variable `x` and an integer `c`, as `(x, least value of x)`. -/
private def lowerBound? : Ast → Option (String × Int)
  | .rel (.ident x _) #[(op, r)] _ =>
    match op, intLit? r with
    | .ge, some c => some (x, c)
    | .gt, some c => some (x, c + 1)
    | _, _ => none
  | .rel l #[(op, .ident x _)] _ =>
    match op, intLit? l with
    | .le, some c => some (x, c)
    | .lt, some c => some (x, c + 1)
    | _, _ => none
  | _ => none

/-- Split relation chains and conjunctions into separate hypotheses. -/
private partial def splitHyp : Ast → Array Ast
  | .logic .and xs _ => xs.foldl (fun acc x => acc ++ splitHyp x) #[]
  | .rel h rest sp =>
    if rest.size ≤ 1 then #[.rel h rest sp]
    else
      let items := #[h] ++ rest.map (·.2)
      (List.range rest.size).toArray.map fun i => .rel items[i]! #[(rest[i]!.1, items[i + 1]!)] sp
  | e => #[e]

/-- Free identifiers in order of first occurrence, and called function variables with their
arities. Binders of sums and products are not free; the variable of a derivative is, since the
derivative is taken at it. -/
private partial def freeNames (bound : List String) (e : Ast) (acc : Array String × Array (String × Nat)) :
    Array String × Array (String × Nat) :=
  match e with
  | .ident n _ =>
    if bound.contains n || (catalogue.find n 0).size > 0 || acc.1.contains n then acc
    else (acc.1.push n, acc.2)
  | .app h args _ =>
    let acc := if isKnown h || acc.2.contains (h, args.size) then acc
      else (acc.1, acc.2.push (h, args.size))
    args.foldl (fun a x => freeNames bound x a) acc
  | .agg _ v lo hi _ _ dv body _ =>
    let acc := (#[lo, hi, dv].filterMap id).foldl (fun a x => freeNames bound x a) acc
    freeNames (v :: bound) body acc
  | .deriv v o body _ =>
    let acc := freeNames bound (.ident v {}) acc
    let acc := (#[o].filterMap id).foldl (fun a x => freeNames bound x a) acc
    freeNames bound body acc
  | .analytic v body _ => freeNames bound body (freeNames bound (.ident v {}) acc)
  | e => e.children.foldl (fun a x => freeNames bound x a) acc

/-- Derivatives whose body mentions no binder of an enclosing sum, product or derivative. -/
private partial def derivatives (bound : List String) : Ast → Array (String × Ast)
  | .deriv v o body _ =>
    let here := if (freeNames [] body (#[], #[])).1.any bound.contains then #[] else #[(v, body)]
    here ++ (#[o].filterMap id).foldl (fun acc x => acc ++ derivatives bound x) #[] ++
      derivatives bound body
  | .agg _ v lo hi _ _ dv body _ =>
    (#[lo, hi, dv].filterMap id).foldl (fun acc x => acc ++ derivatives bound x) #[] ++
      derivatives (v :: bound) body
  | e => e.children.foldl (fun acc x => acc ++ derivatives bound x) #[]

private def numSetTy : NumSet → Ty
  | .integers => .int | .rationals => .rat | .reals => .real | .complexes => .complex
  | .primes => .nat

/-- The parts of a statement before typing. -/
structure Lowered where
  goal : Ast
  hyps : Array Ast
  /-- Variables whose type the condition fixes. -/
  declared : Array (String × Ty)
  /-- Every symbol of the input as a Lean name, in order of appearance. -/
  order : Array String := #[]
deriving Inhabited

/-- Lower a parsed statement: substitute definitions, separate the goal from the hypotheses
and read type declarations off the condition. -/
def lowerStatement (e : WExpr) : Except String Lowered := do
  let e := normalizeSubscripts e
  let (formula, cond) := match e with
    | .app (.sym "Condition") #[f, c] => (f, some c)
    | f => (f, none)
  let mut formula := formula
  let conds := (cond.map conjuncts).getD #[]
  -- Definitions of function variables are substituted, each into the ones after it too.
  let mut defs : Array (String × Array String × WExpr) := #[]
  let mut kept : Array WExpr := #[]
  for c in conds do
    let c := defs.foldl (fun acc (w, ps, rhs) => expand w ps rhs acc) c
    match definition? c with
    | some d => defs := defs.push d
    | none => kept := kept.push c
  for (w, ps, rhs) in defs do
    formula := expand w ps rhs formula
    kept := kept.map (expand w ps rhs)
  let goal ← match formula with
    | .app (.sym "Inequality") #[.app (.sym "Integrate") #[f, .sym z], .sym "Equal", F] => do
      let z := leanName z
      pure (Ast.rel (.deriv z none (← lower F) {}) #[(.eq, ← lower f)] {})
    | f => lowerProp f
  let hyps := (← kept.mapM lowerProp).foldl (fun acc h => acc ++ splitHyp h) #[]
  -- `Element[x, S]` for a variable declares its type.
  let mut declared : Array (String × Ty) := #[]
  let mut rest : Array Ast := #[]
  for h in hyps do
    match h with
    | .elem (.ident x _) dom _ =>
      if declared.any (·.1 == x) then continue
      declared := declared.push (x, numSetTy dom)
      if dom == .primes then rest := rest.push h
    | _ => rest := rest.push h
  -- An integer bounded below by a non-negative number is a natural number.
  let mut hyps2 : Array Ast := #[]
  for h in rest do
    match lowerBound? h with
    | some (x, least) =>
      match declared.findIdx? (·.1 == x) with
      | some i =>
        if declared[i]!.2 == .int && least ≥ 0 then
          declared := declared.set! i (x, .nat)
          if least > 0 then hyps2 := hyps2.push h
        else if declared[i]!.2 == .nat && least ≤ 0 then pure ()
        else hyps2 := hyps2.push h
      | none => hyps2 := hyps2.push h
    | none => hyps2 := hyps2.push h
  -- A bound stated before the declaration made the variable natural is trivial now.
  let hyps3 := hyps2.filter fun h =>
    match lowerBound? h with
    | some (x, least) => !(least ≤ 0 && declared.any (· == (x, .nat)))
    | none => true
  return { goal, hyps := hyps3, declared, order := e.symbols.map leanName }

/-- Types a variable may take, most general first. -/
private def defaultTys : List Ty := [.complex, .real, .int, .nat]

/-- The statement to be typed: free variables with their admissible types, and a hypothesis of
analyticity for every derivative. -/
def Lowered.spec (l : Lowered) : Except String StmtSpec := do
  let derivs := (l.hyps.push l.goal).foldl (fun acc h => acc ++ derivatives [] h) #[]
  let mut analytic : Array Ast := #[]
  for (v, body) in derivs do
    let a : Ast := .analytic v body {}
    if !analytic.contains a then analytic := analytic.push a
  let hyps := l.hyps ++ analytic
  let (names, funs) := (hyps.push l.goal).foldl (fun acc h => freeNames [] h acc)
    ((l.declared.map (·.1)), #[])
  if let some (f, _) := funs.find? fun (f, _) => names.contains f then
    throw s!"{f} is used both as a variable and as a function"
  for (f, ar) in funs do
    if funs.any fun (g, ar') => g == f && ar' != ar then throw s!"{f} is called with different arities"
  let pos (n : String) : Nat := (l.order.findIdx? (· == n)).getD l.order.size
  let names := names.toList.mergeSort (fun a b => pos a ≤ pos b) |>.toArray
  let vars := names.map fun n =>
    match l.declared.find? (·.1 == n) with
    | some (_, t) => (n, [t])
    | none => (n, defaultTys)
  return { goal := l.goal, hyps, vars, funVars := funs }

/-- A translated statement. -/
structure Translation where
  id : String
  input : String
  name : String
  decl : String
  typed : TypedStmt
deriving Inhabited

/-- The Lean name of a formula: `W` and its identifier with dots replaced, `W01_03_02_0001_01`. -/
def declName (id : String) : String := "W" ++ id.map fun c => if c.isAlphanum then c else '_'

private def docText (id input : String) : String :=
  let safe := (input.replace "-/" "- /").replace "/-" "/ -"
  s!"Wolfram `{id}`: `{safe}`"

private def tyRank (t : Ty) : Nat := if t.isNumeric then t.level else 9

/-- Translate one `InputForm` statement. -/
def translate (id input : String) (k : Nat := 4) (budget : Nat := 256) :
    Except String Translation := do
  let e ← parse input
  let l ← lowerStatement e
  let spec ← l.spec
  let ts ← typeStatement catalogue k spec budget
  -- Discrete variables first, then the continuous ones, each in order of first use.
  let sorted := ts.vars.toList.zipIdx.toArray.qsort (fun ((_, a), i) ((_, b), j) =>
    tyRank a < tyRank b || (tyRank a == tyRank b && i < j))
  let ts := { ts with vars := sorted.map (·.1) }
  let name := declName id
  return { id, input, name, typed := ts
           decl := ts.renderDecl {} name (some (docText id input)) }

end
end GenExpr.Wolfram
