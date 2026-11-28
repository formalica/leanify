module

public import GenExpr.Checkers.Verify
public import GenExpr.Checkers.RealArithmetic.Program

/-! Translate the parser's typed tree without reparsing or rounding its intermediate values. -/

namespace GenExpr
public section

private def arithmeticKey (a : Alt) : String :=
  if !a.checkOp.isEmpty then a.checkOp else
  match a.key with
  | "+" => "add" | "-" => if a.result == .nat then "natSub" else "sub" | "*" => "mul"
  | "/" => if a.result == .nat || a.result == .int then "ediv" else "div"
  | "%" => "mod"
  | "^" => if a.params[1]? == some .real then "realPow" else "pow"
  | "sqrt" => match a.result with
    | .nat => "natSqrt" | .int => "intSqrt" | _ => "realSqrt"
  | "abs" => "abs"
  | "narrow" => if a.params == #[.int] then "toNat" else if a.result == .nat then "natFloor" else "floor"
  | "floor" => if a.result == .nat then "natFloor" else "floor"
  | "ceiling" => if a.result == .nat then "natCeil" else "ceil"
  | "log" => if a.result != .real then "log" else if a.arity == 1 then "realLog" else "logb"
  | "ln" => "realLog"
  | "pi" => if a.arity == 0 then "pi" else "primeCount"
  | "binomial" | "C" => "choose"
  | "fibonacci" => "fib"
  | "phi" => "totient"
  | "!" => "factorial" | "!!" => "doubleFactorial"
  | "=" => "eq" | "≠" => "ne" | "<" => "lt" | "≤" => "le" | ">" => "gt" | "≥" => "ge"
  | "iff" => "eq"
  | key => key

private def addOne (e : RealArithmetic.Expr) : RealArithmetic.Expr := .op "add" #[e, .int 1]

private partial def lowerArithmetic (calls : Array String) (e : TExpr) : Except String RealArithmetic.Expr := do
  match e with
  | .lit s _ =>
    let some n := s.toInt? | throw "invalid numeral"
    return .int n
  | .dec w f _ =>
    let some n := (w ++ f).toInt? | throw "invalid decimal"
    return .op "div" #[.int n, .int (10 ^ f.length : Nat)]
  | .var n _ => return .var n
  | .cast _ _ x => lowerArithmetic calls x
  | .node a args =>
    let as ← args.mapM (lowerArithmetic calls)
    if a.template.startsWith selfToken then return .call selfToken as
    if calls.contains a.key then return .call a.key as
    if a.key == "ite" then return .branch as[0]! as[1]! as[2]!
    if a.key == "not" then return .branch as[0]! (.int 0) (.int 1)
    if (a.key == "∧" || a.key == "and") && as.size == 2 then return .branch as[0]! as[1]! (.int 0)
    if a.key == "or" then return .branch as[0]! (.int 1) as[1]!
    if a.key == "→" && as.size == 2 then return .branch as[0]! as[1]! (.int 1)
    let op := RealArithmetic.Expr.op (arithmeticKey a) as
    if a.result == .real then return .op "realOnly" #[op]
    return op
  | .agg k v lo hi ds ls hs body _ =>
    let b ← lowerArithmetic calls body
    if k == .integral then
      let some lo := lo | throw "missing lower integration bound"
      let some hi := hi | throw "missing upper integration bound"
      return .integral v (← lowerArithmetic calls lo) (← lowerArithmetic calls hi) b
    if let some d := ds then return .divisors (k == .prod) v (← lowerArithmetic calls d) b
    let some lo := lo | throw "missing lower bound"
    let a ← lowerArithmetic calls lo
    let a := if ls then addOne a else a
    let some hi := hi | do
      if k == .prod then throw "infinite product needs a separate verifier"
      return b.sumFrom v a
    let z ← lowerArithmetic calls hi
    return .range (k == .prod) v a (if hs then z else addOne z) b

/-- When the source itself does not round, compare before the inserted return conversion. -/
def Typing.exactResult (t : Typing) : Typing :=
  if let some ty := t.narrowedFrom then
    match t.expr with
    | .node _ args =>
      if let some inner := args[0]? then { t with expr := inner, ret := ty, narrowedFrom := none }
      else t
    | _ => t
  else t

def arithmeticProgram (t : Typing) (tables : Array String)
    (exactResult : Bool := false) : Except String RealArithmetic.Program := do
  let calls := tables ++ t.aux.map (fun (n, _, _) => n)
  let result := if exactResult then t.exactResult.expr else t.expr
  let entry : RealArithmetic.Function := ⟨selfToken, t.params.map (·.1), ← lowerArithmetic calls result⟩
  let helpers ← t.aux.mapM fun (n, ps, body) => do
    return (⟨n, ps.map (·.1), ← lowerArithmetic calls body⟩ : RealArithmetic.Function)
  return ⟨entry, helpers⟩

def EvalCtx.arithmeticLookup (ctx : EvalCtx) : RealArithmetic.Lookup := fun name args =>
  if name == selfToken then
    match ctx.previous with
    | some lookup => lookup args
    | none => (ctx.overrides.find? (·.1 == args)).map (·.2)
  else
    let value := (ctx.tables.find? (·.1 == name)).bind fun (_, table) =>
      (table.find? (·.1 == args)).map (·.2)
    value.orElse (fun _ => ctx.tableFallback name args)

end
end GenExpr
