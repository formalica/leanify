module

public import GenExpr.Checkers.RealArithmetic.Number
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.PellMatiyasevic
import GenExpr.Funcs

namespace RealArithmetic
public section

inductive Expr where
  | int (value : Int)
  | var (name : String)
  | op (key : String) (args : Array Expr)
  | call (name : String) (args : Array Expr)
  | bind (name : String) (value body : Expr)
  | branch (test yes no : Expr)
  | range (product : Bool) (name : String) (start stop body : Expr)
  | divisors (product : Bool) (name : String) (arg body : Expr)
  | integral (name : String) (start stop body : Expr)
  | weightedSum (name : String) (start ratio body : Expr)
  deriving Inhabited

structure Function where
  name : String
  params : Array String
  body : Expr

structure Program where
  entry : Function
  helpers : Array Function := #[]

/-- Operations whose evaluation is far more expensive than an arithmetic step. -/
def expensiveOps : List String :=
  ["cos", "sin", "tan", "cosh", "sinh", "tanh", "exp", "log", "realLog", "logb",
   "realSqrt", "asin", "acos", "atan", "asinh", "acosh", "atanh", "gamma", "realGamma",
   "zeta", "realZeta", "digamma", "realPow", "bernoulli"]

/-- Whether the expression may call an expensive transcendental operation. Cheap integer and
rational recurrences keep the unbounded evaluation; only such calls get a work budget. -/
partial def Expr.heavy : Expr → Bool
  | .int _ | .var _ => false
  | .op key args => expensiveOps.contains key || args.any Expr.heavy
  | .call _ args => args.any Expr.heavy
  | .bind _ a b => Expr.heavy a || Expr.heavy b
  | .branch a b c => Expr.heavy a || Expr.heavy b || Expr.heavy c
  | .range _ _ a b c => Expr.heavy a || Expr.heavy b || Expr.heavy c
  | .divisors _ _ a b => Expr.heavy a || Expr.heavy b
  | .integral _ a b c => Expr.heavy a || Expr.heavy b || Expr.heavy c
  | .weightedSum _ _ a b => Expr.heavy a || Expr.heavy b

def Program.heavy (p : Program) : Bool := p.entry.body.heavy || p.helpers.any (·.body.heavy)

/-- Values supplied by the caller, for example the known part of an OEIS table. -/
abbrev Lookup := String → Array Int → Option Int

structure Config where
  budget : Nat := 200000
  precision : UInt32 := 128
  maxDepth : Nat := 512
  /-- Resolve recursive calls only through the caller's lookup. -/
  lookupEntry : Bool := false

inductive Verdict where
  | pass | mismatch (got : Option Int) | unknown (reason : String)
  deriving Repr, Inhabited

private structure State where
  config : Config
  remaining : Nat
  memo : Std.HashMap (String × Array Int) Number := {}

private abbrev Eval := ExceptT String (StateM State)

private def spend (n : Nat := 1) : Eval Unit := do
  let s ← get
  if s.remaining < n then throw "work limit reached"
  set { s with remaining := s.remaining - n }

private def decision (b : Bool) : Number := integer (if b then 1 else 0)

private def compareNumbers (key : String) (a b : Number) : Eval Number := do
  if key == "eq" || key == "ne" then
    let status := equal a b
    if status == 2 then throw "equality undecided"
    return decision ((status == 0) == (key == "eq"))
  let status := compare a b
  if status == 3 then throw "comparison undecided"
  return decision (match key with
    | "lt" => status == 1 | "le" => status != 2 | "gt" => status == 2 | _ => status != 1)

private def unaryNat : Array (String × (Nat → Int)) := #[
  ("fib", fun n => Nat.fastFib n),
  ("lucas", fun n => let (a,b) := Nat.fastFibAux n; (2 * b - a : Nat)),
  ("pell", fun n => Pell.yn (a := 2) (by decide) n),
  ("catalan", fun n => Nat.centralBinom n / (n + 1)),
  ("totient", fun n => Nat.totient n),
  ("mu", fun n => ArithmeticFunction.moebius n),
  ("liouville", fun n => ArithmeticFunction.liouville n),
  ("carmichael", fun n => ArithmeticFunction.carmichael n),
  ("sigma1", fun n => ArithmeticFunction.sigma 1 n),
  ("tau", fun n => ArithmeticFunction.sigma 0 n),
  ("omega", fun n => ArithmeticFunction.cardDistinctFactors n),
  ("bigOmega", fun n => ArithmeticFunction.cardFactors n),
  ("popcount", fun n => (Nat.digits 2 n).sum),
  ("isprime", fun n => if Nat.Prime n then 1 else 0),
  ("dedekindPsi", fun n => GenExpr.Funcs.DedekindPsi n),
  ("subfactorial", fun n => GenExpr.Funcs.subfactorial n),
  ("primorial", fun n => GenExpr.Funcs.primorial n),
  ("factorial", fun n => n.factorial),
  ("doubleFactorial", fun n => Nat.doubleFactorial n)]

private def binaryNat : Array (String × (Nat → Nat → Int)) := #[
  ("rising", fun n k => n.ascFactorial k),
  ("falling", fun n k => n.descFactorial k),
  ("valuation", fun n p => n.factorization p),
  ("sigma", fun k n => ArithmeticFunction.sigma k n),
  ("log", fun b n => Nat.log b n),
  ("digitSum", fun b n => (Nat.digits b n).sum)]

private def natArg (v : Number) : Eval Nat := do
  let some n := v.toInt? | throw "expected a natural number"
  if n < 0 then throw "expected a natural number"
  return n.toNat

private def unaryOp (key : String) (a : Number) (prec : UInt32) : Eval Number := do
  if key == "lucasSigned" then
    let some n := a.toInt? | throw "expected an integer"
    spend (n.natAbs * (1 + n.natAbs.log2))
    return integer (GenExpr.Funcs.LucasL n)
  if let some (_, f) := unaryNat.find? (·.1 == key) then
    let n ← natArg a
    spend (n * (1 + n.log2))
    return integer (f n)
  if key == "fract" then
    let some lo := unary "floor" a prec | throw "floor undecided"
    let some v := binary "sub" a lo prec | throw "fractional part undecided"
    return v
  if key == "natSqrt" || key == "intSqrt" then
    let some n := a.toInt? | throw "expected an integer"
    return integer (Nat.sqrt n.toNat)
  if key == "toNat" then
    let some n := a.toInt? | throw "expected an integer"
    return integer n.toNat
  for (name, op) in [("sec", "cos"), ("csc", "sin"), ("cot", "tan"),
      ("sech", "cosh"), ("csch", "sinh"), ("coth", "tanh")] do
    if key == name then
      spend 20
      let some b := unary op a prec | throw s!"cannot decide {op}"
      let some v := binary "div" (integer 1) b prec | throw s!"cannot decide {key}"
      return v
  -- A transcendental evaluation with argument reduction costs far more than an arithmetic step.
  if ["cos", "sin", "tan", "cosh", "sinh", "tanh", "exp", "log", "realLog", "logb",
      "realSqrt", "asin", "acos", "atan", "asinh", "acosh", "atanh", "gamma", "realGamma",
      "zeta", "realZeta", "digamma", "realPow", "bernoulli"].contains key then
    spend 20
  let some v := unary key a prec | throw s!"cannot decide {key}"
  return v

private def productRange (n : Nat) (f : Nat → Eval Number) (prec : UInt32) : Eval Number := do
  spend n
  let mut out := integer 1
  for k in [0:n] do
    let v ← f k
    let some next := binary "mul" out v prec | throw "cannot calculate product"
    out := next
  return out

private def binomial (a : Number) (n : Nat) (prec : UInt32) : Eval Number := do
  spend (n * (1 + n.log2))
  if let some x := a.toInt? then
    if x ≥ 0 then
      let some v := binary "choose" (integer x) (integer n) prec | throw "work limit reached"
      return v
    else
      let some v := binary "choose" (integer (x.natAbs + n - 1)) (integer n) prec
        | throw "work limit reached"
      if n % 2 == 0 then return v
      let some v := unary "neg" v prec | throw "cannot negate binomial"
      return v
  productRange n (fun k => do
    let some num := binary "sub" a (integer k) prec | throw "cannot calculate binomial numerator"
    let some f := binary "div" num (integer (k + 1)) prec | throw "cannot calculate binomial factor"
    return f) prec

private def fieldOp (key : String) (a b : Number) (prec : UInt32) : Eval Number := do
  let some value := binary key a b prec | throw s!"cannot decide {key}"
  return value

private def bernoulliPolynomial (n : Nat) (x : Number) (prec : UInt32) : Eval Number := do
  if n > 256 then throw "work limit reached"
  spend ((n + 1) * (n + 1))
  let mut value := integer 0
  for j in [0:n+1] do
    let some b := unary "bernoulli" (integer j) prec | throw "cannot decide Bernoulli number"
    let c ← fieldOp "choose" (integer n) (integer j) prec
    let coefficient ← fieldOp "mul" b c prec
    value ← fieldOp "add" (← fieldOp "mul" value x prec) coefficient prec
  return value

private def chebyshev (secondKind : Bool) (index x : Number) (prec : UInt32) : Eval Number := do
  let some n := index.toInt? | throw "expected an integer"
  if secondKind && n == -1 then return integer 0
  let negative := secondKind && n < 0
  let degree := if negative then (-n - 2).toNat else n.natAbs
  spend degree
  let mut prev := integer 1
  if degree == 0 then return integer (if negative then -1 else 1)
  let twice ← fieldOp "mul" (integer 2) x prec
  let mut cur := if secondKind then twice else x
  for _ in [1:degree] do
    let next ← fieldOp "sub" (← fieldOp "mul" twice cur prec) prev prec
    prev := cur
    cur := next
  if negative then fieldOp "mul" (integer (-1)) cur prec else return cur

private def binaryOp (key : String) (a b : Number) (prec : UInt32) : Eval Number := do
  if key == "pow" then
    if let some n := b.toInt? then spend (1 + n.natAbs.log2) else spend 20
  if key == "realPow" then spend 20
  if key == "∣" then
    let some x := a.toInt? | throw "expected an integer divisor"
    let some y := b.toInt? | throw "expected an integer dividend"
    return decision (y % x == 0)
  if ["eq", "ne", "le", "lt", "ge", "gt"].contains key then return ← compareNumbers key a b
  if key == "min" || key == "max" then
    let status := compare a b
    if status == 3 then throw "comparison undecided"
    return if (status == 1) == (key == "min") then a else b
  if key == "ringChoose" then return ← binomial a (← natArg b) prec
  if key == "gcd" || key == "lcm" then
    let some x := a.toInt? | throw "expected an integer"
    let some y := b.toInt? | throw "expected an integer"
    return integer (if key == "gcd" then x.natAbs.gcd y.natAbs else x.natAbs.lcm y.natAbs)
  if key == "bernoulliPoly" then return ← bernoulliPolynomial (← natArg a) b prec
  if key == "chebyshevT" || key == "chebyshevU" then return ← chebyshev (key == "chebyshevU") a b prec
  if key == "jacobi" then
    let some x := a.toInt? | throw "expected an integer"
    let y ← natArg b
    spend (1 + y.log2)
    return integer (jacobiSym x y)
  if key == "pochhammer" || key == "descPochhammer" then
    productRange (← natArg b) (fun k => do
      let offset := if key == "descPochhammer" then -(k : Int) else k
      let some v := binary "add" a (integer offset) prec | throw "cannot calculate factorial factor"
      return v) prec
  else if let some (_, f) := binaryNat.find? (·.1 == key) then
    let x ← natArg a
    let y ← natArg b
    if key == "sigma" && x * (1 + y.log2) > 200000 then throw "work limit reached"
    spend (x + y)
    return integer (f x y)
  else
    let some v := binary key a b prec | throw s!"cannot decide {key}"
    return v

private def operation (key : String) (args : Array Number) (prec : UInt32) : Eval Number := do
  if let ["hypergeom", upper, lower] := key.splitOn "/" then
    let some u := upper.toNat? | throw "invalid hypergeometric parameters"
    let some l := lower.toNat? | throw "invalid hypergeometric parameters"
    if args.size != u + l + 1 then throw "invalid hypergeometric arguments"
    let some z := args.back? | throw "missing hypergeometric argument"
    let top := args.extract 0 u
    let bottom := args.extract u (u + l)
    let stops := top.filterMap fun v => v.toInt?.bind fun n =>
      if n <= 0 then some n.natAbs else none
    let some last := stops.foldl (fun old n => some (min (old.getD n) n)) none
      | throw "nonterminating hypergeometric series"
    spend ((last + 1) * (u + l + 1))
    let mut sum := integer 1
    let mut term := integer 1
    for k in [0:last] do
      term ← fieldOp "mul" term z prec
      for a in top do term ← fieldOp "mul" term (← fieldOp "add" a (integer k) prec) prec
      let mut denom := integer (k + 1)
      for b in bottom do denom ← fieldOp "mul" denom (← fieldOp "add" b (integer k) prec) prec
      if denom.toInt? == some 0 then throw "singular hypergeometric denominator"
      term ← fieldOp "div" term denom prec
      sum ← fieldOp "add" sum term prec
    return sum
  if key == "pairwise" then
    let some first := args[0]? | return integer 1
    for a in args do
      let same ← compareNumbers "eq" first a
      if same.toInt? == some 0 then return integer 0
    return integer 1
  match args.toList with
  | [] =>
    let some v := constant key prec | throw s!"unsupported constant {key}"
    return v
  | [a] => unaryOp key a prec
  | [a, b] => binaryOp key a b prec
  | [a, b, c, z] =>
    if key != "2F1" then throw s!"unsupported operation {key}/4"
    let some value := hypergeometric a b c z prec | throw "cannot decide 2F1"
    return value
  | _ => throw s!"unsupported operation {key}/{args.size}"

partial def Expr.uses (e : Expr) (var : String) : Bool :=
  match e with
  | .var v => v == var
  | .op _ xs | .call _ xs => xs.any (·.uses var)
  | .bind v x b => x.uses var || (v != var && b.uses var)
  | .branch a b c => a.uses var || b.uses var || c.uses var
  | .range _ v a b c | .integral v a b c | .weightedSum v a b c =>
    a.uses var || b.uses var || (v != var && c.uses var)
  | .divisors _ v a b => a.uses var || (v != var && b.uses var)
  | .int _ => false

/-- Factor out q^k from a weighted polynomial, retaining any constant part of the exponent. -/
private partial def weighted (var : String) (term : Expr) :
    Expr × Expr :=
  match term with
  | .op "realOnly" #[x] =>
    let (p,q) := weighted var x
    (.op "realOnly" #[p], q)
  | .op op #[x,y] =>
    if op == "mul" || op == "div" then
      let (a,r) := weighted var x
      let (b,s) := weighted var y
      (.op op #[a,b], .op op #[r,s])
    else if op == "pow" && !x.uses var then
      match y with
      | .var v => if v == var then (.int 1,x) else (term,.int 1)
      | .op "add" #[.var v, k] =>
        if v == var && !k.uses var then (.op "pow" #[x,k], x) else (term,.int 1)
      | .op "add" #[k, .var v] =>
        if v == var && !k.uses var then (.op "pow" #[x,k], x) else (term,.int 1)
      | _ => (term,.int 1)
    else (term,.int 1)
  | _ => (term,.int 1)

/-- Build an infinite sum. The evaluator accepts it only when the extracted ratio
converges and the remaining term is polynomial. -/
def Expr.sumFrom (body : Expr) (index : String) (start : Expr) : Expr :=
  let (polynomial, ratio) := weighted index body
  .weightedSum index start ratio polynomial

/-- Establish a degree bound from the expression before using any samples. -/
private partial def polynomialDegree (var : String) (e : Expr)
    (value : Expr → Eval Number) : Eval Nat := do
  if !e.uses var then return 0
  let degree (e : Expr) := polynomialDegree var e value
  match e with
  | .var _ => return 1
  | .op "realOnly" #[a] | .op "neg" #[a] => degree a
  | .op "add" #[a,b] | .op "sub" #[a,b] => return max (← degree a) (← degree b)
  | .op "mul" #[a,b] => return (← degree a) + (← degree b)
  | .op "div" #[a,b] =>
    if b.uses var then throw "denominator depends on the summation or integration variable"
    degree a
  | .op "pow" #[a,b] =>
    if b.uses var then throw "exponent depends on the summation or integration variable"
    return (← degree a) * (← natArg (← value b))
  | .op "choose" #[a,b] | .op "ringChoose" #[a,b] =>
    if b.uses var then throw "binomial order depends on the summation variable"
    return (← degree a) * (← natArg (← value b))
  | _ => throw "expected a polynomial"

private def differences (values : Array Number) (prec : UInt32) : Eval (Array Number) := do
  let mut row := values
  let mut out := #[]
  for len in [0:values.size] do
    let some first := row[0]? | throw "empty polynomial samples"
    out := out.push first
    row ← (Array.range (values.size - len - 1)).mapM fun i => do
      let some a := row[i]? | throw "missing polynomial sample"
      let some b := row[i+1]? | throw "missing polynomial sample"
      fieldOp "sub" b a prec
  return out

private def integrate (degree : Nat) (a b : Number) (f : Number → Eval Number)
    (prec : UInt32) : Eval Number := do
  spend ((degree + 1) * (degree + 1) * 4)
  let width ← fieldOp "sub" b a prec
  let vs ← (Array.range (degree + 1)).mapM fun (i : Nat) => do
    f (← fieldOp "add" a (← fieldOp "mul" width (integer (i : Int)) prec) prec)
  let ds ← differences vs prec
  let mut basis : Array Number := #[integer 1]
  let mut total := integer 0
  for i in [0:ds.size] do
    let some delta := ds[i]? | throw "missing polynomial difference"
    let mut area := integer 0
    for j in [0:basis.size] do
      let some c := basis[j]? | throw "missing polynomial coefficient"
      area ← fieldOp "add" area (← fieldOp "div" c (integer (j+1)) prec) prec
    total ← fieldOp "add" total (← fieldOp "mul" area delta prec) prec
    basis ← (Array.range (basis.size + 1)).mapM fun j => do
      let prev := if j == 0 then integer 0 else basis[j-1]?.getD (integer 0)
      let atJ := basis[j]?.getD (integer 0)
      let coeff ← fieldOp "sub" prev (← fieldOp "mul" (integer i) atJ prec) prec
      fieldOp "div" coeff (integer (i+1)) prec
  fieldOp "mul" width total prec

private def weightedSum (degree start : Nat) (q : Number) (f : Number → Eval Number)
    (prec : UInt32) : Eval Number := do
  let one := integer 1
  let some abs := unary "abs" q prec | throw "cannot establish the geometric ratio"
  if compare abs one != 1 || equal q (integer 0) != 1 then
    throw "geometric ratio must have absolute value strictly between zero and one"
  spend ((degree + 1) * (degree + 1) * 2)
  let vs ← (Array.range (degree + 1)).mapM (fun i => f (integer ((start + i : Nat) : Int)))
  let ds ← differences vs prec
  let denominator ← fieldOp "sub" one q prec
  let step ← fieldOp "div" q denominator prec
  let mut factor ← fieldOp "div" one denominator prec
  let mut sum := integer 0
  for d in ds do
    sum ← fieldOp "add" sum (← fieldOp "mul" d factor prec) prec
    factor ← fieldOp "mul" factor step prec
  fieldOp "mul" sum (← fieldOp "pow" q (integer start) prec) prec

mutual

private partial def eval (p : Program) (lookup : Lookup) (locals : List (String × Number))
    (depth : Nat) (e : Expr) : Eval Number := do
  spend
  let prec := (← get).config.precision
  match e with
  | .int n => return integer n
  | .var v =>
    let some (_, n) := locals.find? (·.1 == v) | throw s!"unbound variable {v}"
    return n
  | .op "implies" #[premise, conclusion] =>
    let condition ← eval p lookup locals depth premise
    if condition.toInt? == some 0 then return integer 1
    eval p lookup locals depth conclusion
  | .op key args => operation key (← args.mapM (eval p lookup locals depth)) prec
  | .call f args =>
    let values ← args.mapM (eval p lookup locals depth)
    let indices := values.mapM Number.toInt?
    if let some xs := indices then
      if let some n := lookup f xs then return integer n
    if f == p.entry.name && (← get).config.lookupEntry then
      throw "earlier term unavailable"
    let some body := (if f == p.entry.name then some p.entry else p.helpers.find? (·.name == f))
      | throw s!"value unavailable for {f}"
    applyFunction p lookup depth body values indices
  | .bind var val body =>
    let x ← eval p lookup locals depth val
    eval p lookup ((var, x) :: locals) depth body
  | .branch test yes no =>
    let some b := (← eval p lookup locals depth test).toInt? | throw "condition undecided"
    eval p lookup locals depth (if b == 0 then no else yes)
  | .range product var start stop body =>
    let lo ← natArg (← eval p lookup locals depth start)
    let hi ← natArg (← eval p lookup locals depth stop)
    spend (hi - lo)
    fold p lookup locals depth product var ((List.range (hi-lo)).map (lo + ·)) body
  | .divisors product var arg body =>
    let n ← natArg (← eval p lookup locals depth arg)
    spend n
    let ds := (List.range n).map (·+1) |>.filter fun d => n % d == 0
    fold p lookup locals depth product var ds body
  | .integral var start stop body =>
    let f := eval p lookup locals depth
    let lo ← f start
    let hi ← f stop
    let degree ← polynomialDegree var body f
    integrate degree lo hi (fun x => eval p lookup ((var, x) :: locals) depth body) prec
  | .weightedSum var start ratio body =>
    let f := eval p lookup locals depth
    let lo ← natArg (← f start)
    let q ← f ratio
    let degree ← polynomialDegree var body f
    weightedSum degree lo q (fun x => eval p lookup ((var, x) :: locals) depth body) prec

private partial def fold (p : Program) (lookup : Lookup) (locals : List (String × Number))
    (depth : Nat) (product : Bool) (var : String) (items : List Nat) (body : Expr) : Eval Number := do
  let prec := (← get).config.precision
  let mut total := integer (if product then 1 else 0)
  for i in items do
    let v ← eval p lookup ((var, integer i) :: locals) depth body
    total ← binaryOp (if product then "mul" else "add") total v prec
  return total

private partial def applyFunction (p : Program) (lookup : Lookup) (depth : Nat) (f : Function)
    (values : Array Number) (indices : Option (Array Int)) : Eval Number := do
  if f.params.size != values.size then throw "wrong number of arguments"
  if depth ≥ (← get).config.maxDepth then throw "recursion limit reached"
  let key := indices.map fun xs => (f.name, xs)
  if let some k := key then
    if let some v := (← get).memo[k]? then return v
  let result ← eval p lookup (Array.zip f.params values).toList (depth + 1) f.body
  if let some k := key then modify fun s => { s with memo := s.memo.insert k result }
  return result

end

def Program.evaluate (p : Program) (args : Array Int) (lookup : Lookup := fun _ _ => none)
    (config : Config := {}) : Except String Number :=
  (applyFunction p lookup 0 p.entry (args.map integer) (some args)).run.run'
    { config, remaining := config.budget }

/-- `evaluate` together with the work it spent, so a caller checking many points can share one
budget over all of them. -/
def Program.evaluateSpent (p : Program) (args : Array Int) (lookup : Lookup := fun _ _ => none)
    (config : Config := {}) : Except String Number × Nat :=
  let (result, state) := (applyFunction p lookup 0 p.entry (args.map integer) (some args)).run.run
    { config, remaining := config.budget }
  (result, config.budget - state.remaining)

/-- A pass is exact equality. A nonzero error bound enclosing the expected value is undecided. -/
def Program.check (p : Program) (args : Array Int) (expected : Int)
    (lookup : Lookup := fun _ _ => none) (config : Config := {}) : Verdict := Id.run do
  let mut reason := "equality undecided"
  for precision in #[config.precision, config.precision * 2, config.precision * 4] do
    match p.evaluate args lookup { config with precision } with
    | .error e =>
      reason := e
      if !(e.startsWith "cannot decide" || e.endsWith "undecided") then return .unknown e
    | .ok got =>
      match equal got (integer expected) with
      | 0 => return .pass
      | 1 => return .mismatch got.toInt?
      | _ => pure ()
  return .unknown reason

/-- `check` together with the total work spent over its precision retries. -/
def Program.checkSpent (p : Program) (args : Array Int) (expected : Int)
    (lookup : Lookup := fun _ _ => none) (config : Config := {}) : Verdict × Nat := Id.run do
  let mut reason := "equality undecided"
  let mut spent := 0
  for precision in #[config.precision, config.precision * 2, config.precision * 4] do
    let (result, cost) := p.evaluateSpent args lookup { config with precision }
    spent := spent + cost
    match result with
    | .error e =>
      reason := e
      if !(e.startsWith "cannot decide" || e.endsWith "undecided") then return (.unknown e, spent)
    | .ok got =>
      match equal got (integer expected) with
      | 0 => return (.pass, spent)
      | 1 => return (.mismatch got.toInt?, spent)
      | _ => pure ()
  return (.unknown reason, spent)

end
end RealArithmetic
