module
public import GenExpr.Infer
public meta import GenExpr.Infer
public import GenExpr.Normalize
public meta import GenExpr.Normalize

/-!
Printing typed expressions as Lean source.

Two things happen here that are not simple traversal:

* **aggregator lowering.** A binder becomes a `Finset`, a `tsum` with a shifted index, or an
  interval integral, depending on its bounds;
* **cast placement.** A cast is written as an ascription, and a subtree of nothing but literals
  is ascribed once at its root so that Lean does not default it to `ℕ`.

The truncation-safe reordering that `ℕ` needs is *not* here: it is applied in `GenExpr.Infer`,
so that the interpreter and this printer always see the same term.

Bodies are emitted with `«self»` where the definition calls itself, so the same body can be
re-rendered under a different name.
-/

namespace GenExpr
public section

/-- Placeholder standing for the name of the definition being built. -/
def selfToken : String := "«self»"

structure RenderStyle where
  /-- Emit `n !` (needs `open Nat`) instead of `Nat.factorial n`. -/
  postfixFactorial : Bool := false
  /-- Inside an all-literal subtree that is already ascribed as a whole. -/
  bareLiterals : Bool := false
deriving Inhabited

/-! ## Rendering -/

/-- Fills `{0}`, `{1}`, … with `args` and the named placeholders `{v}`, `{T}`, `{b}` with
`named`, in one pass, so that braces inside a filled-in argument — a multiset literal `{1}` — are
never mistaken for a placeholder. -/
private def fillAll (template : String) (args : Array String)
    (named : List (String × String) := []) : String := Id.run do
  let cs := template.toList.toArray
  let mut out := ""
  let mut i := 0
  for _ in [0:cs.size] do
    if i ≥ cs.size then break
    if cs[i]! == '{' then
      let close := (List.range 4).find? fun d => cs[i + 1 + d]? == some '}'
      if let some d := close then
        let key := String.ofList (cs.extract (i + 1) (i + 1 + d)).toList
        let val := match key.toNat? with
          | some n => args[n]?
          | none => named.lookup key
        if let some r := val then
          out := out ++ r
          i := i + 2 + d
          continue
    out := out.push cs[i]!
    i := i + 1
  return out

private def fill (template : String) (args : Array String) : String := fillAll template args

private def paren (need : Bool) (s : String) : String := if need then "(" ++ s ++ ")" else s

/-- A subtree of nothing but numerals carries no type information of its own. A power with a
non-natural exponent is not such a subtree: its exponent has a type of its own. -/
private partial def allLiterals : TExpr → Bool
  | .lit .. | .dec .. => true
  | .node a args =>
    a.transparent && args.all allLiterals &&
      !(a.key == "^" && (args[1]?.any fun y => y.ty != .nat))
  | _ => false

/-- Numerals combined by arithmetic only, powers included. -/
private partial def literalOnly : TExpr → Bool
  | .lit .. | .dec .. => true
  | .node a args => a.transparent && args.all literalOnly
  | _ => false

mutual

/-- `ctx` is the precedence of the position the term appears in. -/
partial def render (st : RenderStyle) (ctx : Nat) : TExpr → String
  | .lit t _ => t
  | .dec w f ty =>
    if ty == .rat || st.bareLiterals then paren (ctx > 1023) s!"{w}.{f}"
    else s!"({w}.{f} : {ty.render})"
  | .var n _ => n
  | .cast s d e =>
    let pinned := s!"(({render st 0 e} : {s.render}) : {d.render})"
    match e with
    | .node a _ => if a.generic then pinned else s!"({render st 0 e} : {d.render})"
    -- A binder elaborated at the target type would move the cast inside it.
    | .agg .. | .bind .. => pinned
    | _ => s!"({render st 0 e} : {d.render})"
  | e@(.node a args) =>
    -- `floor` on ℕ and similar identities add no syntax, so precedence passes straight through.
    if a.template == "{0}" && args.size == 1 then render st ctx args[0]!
    -- One ascription pins an all-literal subtree that Lean would otherwise default to `ℕ`.
    else if a.result != .nat && a.result.isNumeric && allLiterals e && !st.bareLiterals then
      s!"({fill a.template (renderArgs { st with bareLiterals := true } a args)} : {a.result.render})"
    else paren (a.prec < ctx) (fill a.template (renderArgs st a args))
  | .agg kind v lo hi dv _ hiStrict body ty =>
    -- A big operator parses its body at precedence 67, so it needs no parentheses as the body
    -- of another; as an operand it gets them, which is required above 67 and clearer below.
    paren (ctx != 0 && ctx != 67) (renderAgg st kind v lo hi dv hiStrict body ty)
  | .bind a v vt args body =>
    -- The binder of a `fun` is annotated unless it is complex: a cast `(x : ℂ)` in the body
    -- would otherwise make Lean infer `x : ℂ`. A numeral body gets its type too.
    let binder := if vt == .complex then v else s!"({v} : {vt.render})"
    let b := match body with
      | .lit t ty => s!"({t} : {ty.render})"
      | _ => render st 0 body
    paren (a.prec < ctx)
      (fillAll a.template (renderArgs st a args)
        [("v", v), ("V", binder), ("T", vt.render), ("b", b)])

partial def renderArgs (st : RenderStyle) (a : Alt) (args : Array TExpr) : Array String :=
  args.mapIdx fun i x =>
    -- The exponent of a non-natural power has a type of its own, and so has a numeral base:
    -- neither can be read off the context.
    let ownTy := a.key == "^" && (args[1]?.any fun y => y.ty != .nat)
    let st := if ownTy then { st with bareLiterals := false } else st
    if ownTy && i == 0 && x.isLiteral && x.ty != .nat then
      match x with
      | .lit t ty => s!"({t} : {ty.render})"
      | _ => render st 1024 x
    else if ownTy && i == 1 && x.ty != .nat && literalOnly x && !allLiterals x then
      s!"({render st 0 x} : {x.ty.render})"
    else render st (a.argPrec[i]?.getD 1024) x

/-- The finite set a bounded sum or product ranges over. The index is an integer when its lower
bound is; a natural index whose upper bound is only an integer stops at `(hi + 1).toNat`, which
is empty exactly when the integer range is. -/
private partial def renderRange (st : RenderStyle) (l h : TExpr) (hiStrict : Bool) : String :=
  if l.ty == .int then
    let op := if hiStrict then "Finset.Ico" else "Finset.Icc"
    s!"{op} ({render st 0 l} : ℤ) {render st 1024 h}"
  else
    let hiTerm :=
      if h.ty == .int then
        if hiStrict then some s!"{render st 1024 h}.toNat" else some s!"({render st 65 h} + 1).toNat"
      else none
    match l, hiTerm with
    | .lit "0" _, some ht => s!"Finset.range {ht}"
    | _, some ht => s!"Finset.Ico {render st 1024 l} {ht}"
    | .lit "0" _, none =>
      if hiStrict then s!"Finset.range {render st 1024 h}"
      else s!"Finset.range ({render st 65 h} + 1)"
    | _, none =>
      if hiStrict then s!"Finset.Ico {render st 1024 l} {render st 1024 h}"
      else s!"Finset.Icc {render st 1024 l} {render st 1024 h}"

partial def renderAgg (st : RenderStyle) (kind : AggKind) (v : String) (lo hi dv : Option TExpr)
    (hiStrict : Bool) (body : TExpr) (ty : Ty) : String :=
  -- The body is the rightmost part, so it needs no precedence context of its own.
  match kind, dv, lo, hi with
  | _, some d, _, _ =>
    let sym := if kind == .prod then "∏" else "∑"
    s!"{sym} {v} ∈ Nat.divisors {render st 1024 d}, {render st 67 body}"
  | .integral, none, some l, some h =>
    s!"∫ {v} in ({render st 0 l} : ℝ)..{render st 0 h}, {render st 60 body}"
  | .integral, none, some l, none => s!"∫ {v} in Set.Ioi ({render st 0 l} : ℝ), {render st 60 body}"
  | .integral, none, none, some h => s!"∫ {v} in Set.Iio ({render st 0 h} : ℝ), {render st 60 body}"
  | .integral, none, none, none => s!"∫ {v} : ℝ, {render st 60 body}"
  | _, none, some l, some h =>
    let sym := if kind == .prod then "∏" else "∑"
    s!"{sym} {v} ∈ {renderRange st l h hiStrict}, {render st 67 body}"
  | _, none, some l, none =>
    -- Unbounded: reindex from zero rather than guarding inside the body.
    let sym := if kind == .prod then "∏'" else "∑'"
    let shifted :=
      match l with
      | .lit "0" _ => body
      | .lit s .nat => substVar v (natPlus (s.toNat!) (.var v .nat)) body
      | _ =>
        if l.ty == .nat then substVar v (.node natAddAlt #[.var v .nat, l]) body
        else substVar v (.node intAddAlt #[.cast .nat .int (.var v .nat), l]) body
    s!"{sym} {v} : ℕ, {render st 67 shifted}"
  | _, none, none, none =>
    let sym := if kind == .prod then "∏'" else "∑'"
    s!"{sym} {v} : ℤ, {render st 67 body}"
  | _, _, _, _ => s!"«unsupported {kind} over {ty.render}»"

end

/-! ## Definitions -/

/-- Whether the body calls the definition being built. -/
partial def usesSelf : TExpr → Bool
  | .node a args => a.template.startsWith selfToken || args.any usesSelf
  | e => (TExpr.children e).any usesSelf

/-- A recursive call inside the argument of another, as in `a(n - a(n-1))`. Lean cannot see such
a definition terminate, so it needs fuel. -/
partial def nestedSelf : TExpr → Bool
  | .node a args =>
    (a.template.startsWith selfToken && args.any usesSelf) || args.any nestedSelf
  | e => (TExpr.children e).any nestedSelf

/-- How a recursive definition is written, from the cheapest form to the one that always
elaborates. Each rung is tried only if the one below fails to elaborate.

* `structural`: pattern arms on a single `ℕ` argument; Lean finds the termination argument
  itself, including for non-structural calls such as `a((n+1)/2)`;
* `wellFounded`: `if n < B then … else …` with `termination_by`, the only form for `ℤ` arguments;
* `fuel`: an auxiliary `go` that counts down, total by construction but proving nothing about
  termination of the original recursion. -/
inductive RecForm where
  | none
  | structural
  | wellFounded
  | fuel
deriving DecidableEq, Repr, Inhabited

namespace RecForm

def name : RecForm → String
  | .none => "none" | .structural => "structural" | .wellFounded => "well-founded"
  | .fuel => "fuel"

/-- This rung and every rung above it. -/
def ladder : RecForm → Array RecForm
  | .none => #[.none]
  | .structural => #[.structural, .wellFounded, .fuel]
  | .wellFounded => #[.wellFounded, .fuel]
  | .fuel => #[.fuel]

end RecForm

/-- The lowest rung the shape of the term allows. -/
def recFormOf (t : Typing) : RecForm :=
  if !usesSelf t.expr then .none
  else if nestedSelf t.expr || t.params.size != 1 then .fuel
  else if t.params[0]!.2 == .nat then .structural
  else .wellFounded

private def dedupStrings (xs : Array String) : Array String :=
  (xs.foldl (fun acc s => if acc.contains s then acc else acc.push s) #[]).qsort (· < ·)

/-- Modules a term needs: those of its alternatives, of every type it mentions, and of the way
its aggregators are lowered. -/
def exprImports (e : TExpr) : Array String :=
  e.imports ++ (e.types.map Builtins.typeImports).flatten ++
    (e.aggregators.map fun (k, bounded, dv) => Builtins.aggImports k bounded dv).flatten

/-- Modules the declaration needs, sorted and without duplicates. -/
def typingImports (t : Typing) : Array String :=
  dedupStrings <|
    exprImports t.expr ++ (t.aux.map fun (_, ps, b) =>
      exprImports b ++ (ps.map fun (_, ty) => Builtins.typeImports ty).flatten).flatten ++
    (t.params.map fun (_, ty) => Builtins.typeImports ty).flatten ++ Builtins.typeImports t.ret

/-- The body alone, with `«self»` where the definition recurses. Stored as-is, so the same body
can later be re-rendered under a different name. -/
def renderBody (st : RenderStyle) (t : Typing) : String :=
  render st 0 t.expr

private def binders (t : Typing) : String :=
  String.join (t.params.toList.map fun (n, ty) => s!" ({n} : {ty.render})")

/-- A plain `def` for a name, used for auxiliary definitions found in the input. -/
def renderAux (st : RenderStyle) (name : String) (params : Array (String × Ty)) (body : TExpr) :
    String :=
  let bs := String.join (params.toList.map fun (n, ty) => s!" ({n} : {ty.render})")
  let kw := if body.computable then "def" else "noncomputable def"
  s!"{kw} {name}{bs} : {body.ty.render} :=\n  {render st 0 body}"

/-- A proposition with its free variables bound: what a database stores for a `Prop` goal. -/
def renderStatement (st : RenderStyle) (t : Typing) : String :=
  let body := render st 0 t.expr
  match t.params.toList with
  | [] => body
  | [(n, ty)] => s!"∀ {n} : {ty.render}, {body}"
  | ps => "∀" ++ String.join (ps.map fun (n, ty) => s!" ({n} : {ty.render})") ++ s!", {body}"

private def lit (x : Int) : String := if x < 0 then s!"({x})" else toString x

/-- `if n = 1 then 4 else if … else fallback`, over every parameter. -/
private def baseChain (names : Array String) (patched : Array (Array Int × Int))
    (fallback : String) : String :=
  let cond (a : Array Int) : String :=
    String.intercalate " ∧ " ((Array.zip names a).toList.map fun (n, x) => s!"{n} = {lit x}")
  patched.foldr (fun (a, x) acc => s!"if {cond a} then {lit x} else {acc}") fallback

/-- A complete declaration. `patched` lists values supplied as base cases, keyed by their actual
arguments, so that data starting at index 1 is not mis-rendered as starting at 0. `junk` is the
value returned where nothing is known — below the data, or out of fuel; verification renders it
twice with different values to tell a point that depended on it. A `Prop` becomes a theorem. -/
def renderDef (st : RenderStyle) (t : Typing) (name : String)
    (patched : Array (Array Int × Int) := #[]) (form : RecForm := recFormOf t) (junk : Int := 0) :
    String :=
  let body := (renderBody st t).replace selfToken name
  let sig := s!"{name}{binders t} : {t.ret.render}"
  let kw := if t.computable then "def" else "noncomputable def"
  let ty := String.intercalate " → " (t.params.toList.map (·.2.render) ++ [t.ret.render])
  let names := t.params.map (·.1)
  let v := names[0]?.getD "n"
  let natArg := t.params.size == 1 && t.params[0]!.2 == .nat
  if t.ret == .prop then
    s!"def {name} : Prop := {renderStatement st t}"
  else
  match form with
  | .none =>
    if patched.isEmpty then s!"{kw} {sig} :=\n  {body}"
    else if natArg then
      let arms := patched.toList.map fun (a, x) => s!"  | {a[0]!} => {lit x}"
      s!"{kw} {name} : {ty}\n" ++ String.intercalate "\n" (arms ++ [s!"  | {v} => {body}"])
    else s!"{kw} {sig} :=\n  {baseChain names patched body}"
  | .structural =>
    -- Every index below the general case gets an arm, so a recursive call always lands on a
    -- smaller one. Indices outside the data get the junk value.
    let b := patched.foldl (fun m (a, _) => max m ((a[0]?.getD 0).toNat + 1)) 0
    let valueAt (i : Nat) : String :=
      match patched.find? fun (a, _) => a[0]? == some (i : Int) with
      | some (_, x) => lit x
      | none => lit junk
    let arms := (List.range b).map fun i => s!"  | {i} => {valueAt i}"
    let general :=
      if b == 0 then s!"  | {v} => {body}"
      else
        let shifted := simplifyOffsets v (substVar v (natPlus b (.var v .nat)) t.expr)
        s!"  | {v} + {b} => " ++ (render st 0 shifted).replace selfToken name
    s!"{kw} {name} : {ty}\n" ++ String.intercalate "\n" (arms ++ [general])
  | .wellFounded =>
    let firstGeneral := patched.foldl (fun m (a, _) => max m ((a[0]?.getD 0) + 1)) 0
    let lowest := patched.foldl (fun m (a, _) => min m (a[0]?.getD 0)) firstGeneral
    let guarded :=
      if patched.isEmpty then body
      else s!"if {v} < {lit firstGeneral} then {baseChain names patched (lit junk)} else {body}"
    let measure :=
      if natArg then v
      else if lowest == 0 then s!"{v}.toNat"
      else s!"({v} - {lit lowest}).toNat"
    s!"{kw} {sig} :=\n  {guarded}\ntermination_by {measure}\ndecreasing_by all_goals omega"
  | .fuel =>
    let inner := (renderBody st t).replace selfToken "go fuel"
    let size := String.intercalate " + " (t.params.toList.map fun (n, pty) =>
      if pty == .nat then n else s!"{n}.natAbs")
    let size := if t.params.size == 1 then size else s!"({size})"
    let wild := String.join (names.toList.map fun _ => ", _")
    let pats := String.join (names.toList.map fun n => s!", {n}")
    let goTy := String.intercalate " → " ("ℕ" :: (t.params.toList.map (·.2.render)) ++
      [t.ret.render])
    s!"{kw} {sig} :=\n  go (2 * {size} + 2){String.join (names.toList.map (" " ++ ·))}\n" ++
      s!"where\n  go : {goTy}\n    | 0{wild} => {lit junk}\n" ++
      s!"    | fuel + 1{pats} => {baseChain names patched inner}"

end
end GenExpr
