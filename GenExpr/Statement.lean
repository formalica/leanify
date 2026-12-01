module
public import GenExpr.Render
public meta import GenExpr.Render

/-!
Typing and printing a stated proposition: a goal under hypotheses, universally quantified over
its free variables.

The free variables carry no types in the input. Each comes with the types it may take, most
general first — a complex variable unless something says otherwise — and the search picks the
most general assignment under which the goal and every hypothesis have a reading. A variable is
narrowed only when it has to be: `Fibonacci[n]` with only `Nat.fib` available makes `n : ℕ`,
while `Gamma[n]` keeps `n : ℂ`.

Function variables (`f[z]`, `Subscript[a, k]` with a symbolic `k`) return `ℂ`. Their arguments go
the other way: the narrowest type every call accepts is the most general statement, since a
claim about all `a : ℕ → ℂ` covers more than one about all `a : ℂ → ℂ` used only at integers.
-/

namespace GenExpr
public section

/-- A statement whose free variables still need types. -/
structure StmtSpec where
  goal : Ast
  hyps : Array Ast := #[]
  /-- Free variables in binder order, each with the types it may take, most general first. -/
  vars : Array (String × List Ty) := #[]
  /-- Function variables with their arities. -/
  funVars : Array (String × Nat) := #[]
deriving Inhabited

structure TypedStmt where
  vars : Array (String × Ty)
  /-- Each function variable with its argument types and result type. -/
  funVars : Array (String × Array Ty × Ty)
  hyps : Array TExpr
  goal : TExpr
  cost : Nat
deriving Inhabited

/-- Argument types of a function variable, narrowest first. -/
def funArgTys : List Ty := [.nat, .int, .real, .complex]

def funVarAlt (name : String) (args : Array Ty) (ret : Ty) : Alt :=
  { key := name
    template := name ++ String.join ((List.range args.size).map fun i => s!" \{{i}}")
    params := args, result := ret, computable := false, prec := 1023
    argPrec := Array.replicate args.size 1024 }

/-- Every vector `v` with `v[i] < bounds[i]` whose entries sum to `s`. -/
partial def stepVectors (bounds : List Nat) (s : Nat) : List (List Nat) :=
  match bounds with
  | [] => if s == 0 then [[]] else []
  | b :: rest => (List.range (min b (s + 1))).flatMap fun i => (stepVectors rest (s - i)).map (i :: ·)

/-- The cheapest reading of the statement with the variables at `tys` and the function
variables taking arguments of `fts`, if there is one. -/
def typeAt (reg : Registry) (k : Nat) (spec : StmtSpec) (tys fts : Array Ty) :
    Option TypedStmt := do
  let funs := (spec.funVars.zip fts).map fun ((n, ar), t) => (n, Array.replicate ar t, Ty.complex)
  let reg : Registry := { alts := reg.alts ++ funs.map fun (n, a, r) => funVarAlt n a r }
  let vars := (spec.vars.zip tys).map fun ((n, _), t) => (n, t)
  let ctx : ICtx := { reg, k, vars }
  let g ← (inferProp ctx spec.goal).head?
  let hs ← spec.hyps.mapM fun h => (inferProp ctx h).head?
  return { vars, funVars := funs, hyps := hs.map (·.expr), goal := g.expr
           cost := hs.foldl (fun acc c => acc + c.cost) g.cost }

/-- The most general typing: as few narrowing steps on the variables as possible, then as few
widening steps on the function variables. At most `budget` assignments are tried. -/
def typeStatement (reg : Registry) (k : Nat) (spec : StmtSpec) (budget : Nat := 256) :
    Except String TypedStmt := do
  let varBounds := spec.vars.toList.map fun (_, opts) => opts.length
  if varBounds.any (· == 0) then throw "a variable has no admissible type"
  let maxVarSteps := varBounds.foldl (fun acc b => acc + (b - 1)) 0
  let funBounds := spec.funVars.toList.map fun _ => funArgTys.length
  let maxFunSteps := funBounds.foldl (fun acc b => acc + (b - 1)) 0
  let mut tries := 0
  for s in [0:maxVarSteps + 1] do
    for vs in stepVectors varBounds s do
      let tys := ((spec.vars.toList.zip vs).map fun ((_, opts), i) => opts[i]!).toArray
      for t in [0:maxFunSteps + 1] do
        for fs in stepVectors funBounds t do
          tries := tries + 1
          if tries > budget then throw "no typing found within the search budget"
          let fts := (fs.map fun i => funArgTys[i]!).toArray
          if let some r := typeAt reg k spec tys fts then return r
  throw "no typing"

/-! ## Printing -/

private def isTrivial (e : TExpr) : Bool :=
  match e with
  | .node a _ => a.template == "True"
  | _ => false

/-- Scoped namespaces the statement needs opened, such as `ComplexOrder`. -/
def TypedStmt.opens (ts : TypedStmt) : Array String :=
  ((ts.hyps.push ts.goal).map TExpr.opens).flatten.foldl
    (fun acc s => if acc.contains s then acc else acc.push s) #[]

private def fnTyRender (args : Array Ty) (ret : Ty) : String :=
  String.intercalate " → " ((args.push ret).toList.map Ty.render)

/-- `(a b : ℂ) (n : ℕ)`: consecutive binders of the same type share parentheses. -/
def renderBinders (bs : Array (String × String)) : String := Id.run do
  let mut groups : Array (Array String × String) := #[]
  for (n, ty) in bs do
    match groups.back? with
    | some (ns, t) =>
      if t == ty then groups := groups.pop.push (ns.push n, t)
      else groups := groups.push (#[n], ty)
    | none => groups := groups.push (#[n], ty)
  return String.intercalate " " (groups.toList.map fun (ns, t) =>
    "(" ++ String.intercalate " " ns.toList ++ " : " ++ t ++ ")")

/-- `∀ binders, h₁ → h₂ → goal`. Hypotheses that the types make trivial are dropped. -/
def TypedStmt.render (st : RenderStyle) (ts : TypedStmt) : String :=
  let binders := ts.vars.map (fun (n, t) => (n, t.render)) ++
    ts.funVars.map fun (n, a, r) => (n, fnTyRender a r)
  let hyps := (ts.hyps.filter (!isTrivial ·)).map (GenExpr.render st 26)
  let body := String.join (hyps.toList.map (· ++ " → ")) ++ GenExpr.render st 25 ts.goal
  if binders.isEmpty then body else s!"∀ {renderBinders binders}, {body}"

/-- `def name : Prop := …`, preceded by the `open scoped` the statement needs. -/
def TypedStmt.renderDecl (st : RenderStyle) (ts : TypedStmt) (name : String)
    (doc : Option String := none) : String :=
  let opens := String.join (ts.opens.toList.map fun o => s!"open scoped {o} in\n")
  let docStr := match doc with
    | some d => s!"/-- {d} -/\n"
    | none => ""
  opens ++ docStr ++ s!"def {name} : Prop :=\n  {ts.render st}"

end
end GenExpr
