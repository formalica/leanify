module

public import Lean
public meta import Lean
public import GenExpr.Checkers.RealArithmetic.Program
public meta import GenExpr.Checkers.RealArithmetic.Program

/-! Turn elaborated Lean terms into the same arithmetic program used for value checks. -/

namespace RealArithmetic

open Lean Meta Elab Command Term

private meta def known : Array (String × String × Nat) := #[
  ("Nat.succ", "succ", 1), ("Nat.add", "add", 2), ("Nat.sub", "natSub", 2),
  ("Nat.mul", "mul", 2), ("Nat.div", "ediv", 2), ("Nat.mod", "mod", 2), ("Nat.pow", "pow", 2),
  ("Int.add", "add", 2), ("Int.sub", "sub", 2), ("Int.mul", "mul", 2),
  ("Int.ediv", "ediv", 2), ("Int.emod", "mod", 2), ("Int.neg", "neg", 1),
  ("Int.toNat", "toNat", 1), ("Int.natAbs", "abs", 1), ("Int.sign", "sign", 1),
  ("Nat.floor", "natFloor", 1), ("Nat.ceil", "natCeil", 1),
  ("Int.floor", "floor", 1), ("Int.ceil", "ceil", 1), ("Int.fract", "fract", 1),
  ("round", "round", 1),
  ("Nat.sqrt", "natSqrt", 1), ("Int.sqrt", "intSqrt", 1), ("Real.sqrt", "realSqrt", 1),
  ("Real.exp", "exp", 1), ("Real.log", "realLog", 1), ("Real.logb", "logb", 2),
  ("Real.sin", "sin", 1), ("Real.cos", "cos", 1), ("Real.tan", "tan", 1),
  ("Real.arcsin", "asin", 1), ("Real.arccos", "acos", 1), ("Real.arctan", "atan", 1),
  ("Real.sinh", "sinh", 1), ("Real.cosh", "cosh", 1), ("Real.tanh", "tanh", 1),
  ("Real.arsinh", "asinh", 1), ("Real.arcosh", "acosh", 1), ("Real.artanh", "atanh", 1),
  ("Real.rpow", "realPow", 2), ("Real.Gamma", "realGamma", 1), ("Real.sign", "sign", 1),
  ("Real.pi", "pi", 0), ("Real.eulerMascheroniConstant", "EulerGamma", 0),
  ("Complex.I", "i", 0), ("Complex.re", "re", 1), ("Complex.im", "im", 1),
  ("Complex.arg", "arg", 1), ("Complex.exp", "exp", 1), ("Complex.log", "log", 1),
  ("Complex.sin", "sin", 1), ("Complex.cos", "cos", 1), ("Complex.tan", "tan", 1),
  ("Complex.sinh", "sinh", 1), ("Complex.cosh", "cosh", 1), ("Complex.tanh", "tanh", 1),
  ("Complex.Gamma", "gamma", 1), ("Complex.digamma", "digamma", 1),
  ("Complex.besselJ", "besselJ", 2), ("riemannZeta", "zeta", 1),
  ("ordinaryHypergeometric", "2F1", 4),
  ("Nat.factorial", "factorial", 1), ("Nat.doubleFactorial", "doubleFactorial", 1),
  ("Nat.choose", "choose", 2), ("Ring.choose", "ringChoose", 2),
  ("Nat.fib", "fib", 1), ("Nat.fastFib", "fib", 1),
  ("Nat.totient", "totient", 1), ("Nat.primeCounting", "primeCount", 1),
  ("Nat.bell", "bell", 1), ("catalan", "catalan", 1),
  ("GenExpr.Funcs.LucasL", "lucasSigned", 1), ("GenExpr.Funcs.DedekindPsi", "dedekindPsi", 1),
  ("GenExpr.Funcs.subfactorial", "subfactorial", 1), ("GenExpr.Funcs.primorial", "primorial", 1),
  ("Nat.stirlingFirst", "stirlingFirst", 2), ("Nat.stirlingSecond", "stirlingSecond", 2),
  ("Nat.gcd", "gcd", 2), ("Nat.lcm", "lcm", 2), ("Nat.log", "log", 2),
  ("Nat.ascFactorial", "rising", 2), ("Nat.descFactorial", "falling", 2),
  ("Rat.num", "num", 1), ("Rat.den", "den", 1), ("bernoulli", "bernoulli", 1),
  ("harmonic", "harmonic", 1), ("jacobiSym", "jacobi", 2)]

private meta def keyForArithmeticFunction (name : String) : Option (String × Nat) :=
  match name with
  | "ArithmeticFunction.moebius" => some ("mu", 1)
  | "ArithmeticFunction.sigma" => some ("sigma", 2)
  | "ArithmeticFunction.liouville" => some ("liouville", 1)
  | "ArithmeticFunction.carmichael" => some ("carmichael", 1)
  | "ArithmeticFunction.cardDistinctFactors" => some ("omega", 1)
  | "ArithmeticFunction.cardFactors" => some ("bigOmega", 1)
  | "Nat.factorization" => some ("valuation", 2)
  | _ => none

private meta def fvarName (e : Lean.Expr) : String := e.fvarId!.name.toString

private meta def lastArgs (args : Array Lean.Expr) (n : Nat) : Array Lean.Expr :=
  args.extract (args.size - n) args.size

private meta def isName (e : Lean.Expr) (name : String) : Bool :=
  e.getAppFn.constName?.any (·.toString == name)

private meta def realType (e : Lean.Expr) : Bool := isName e "Real"

private meta partial def listElements (e : Lean.Expr) : Option (Array Lean.Expr) := do
  if isName e "List.nil" then return #[]
  if !isName e "List.cons" then none else
    let args := e.getAppArgs
    let xs ← listElements args[2]!
    return #[args[1]!] ++ xs

private meta def scalarType (e : Lean.Expr) : MetaM Lean.Expr := do
  let supported := fun ty : Lean.Expr =>
    ty.constName?.any fun n => ["Nat", "Int", "Rat", "Real", "Complex"].contains n.toString
  let ty ← inferType e
  if supported ty then return ty
  let base ← whnf ty
  unless supported base do throwError "unsupported arithmetic type {ty}"
  return base

mutual

private meta partial def lower (e : Lean.Expr) (external : Array Name) (fuel : Nat) : MetaM Expr := do
  if fuel == 0 then throwError "arithmetic expression is too deep"
  let fuel := fuel - 1
  let e := e.headBeta.consumeMData
  if let .lit (.natVal n) := e then return .int n
  if let .fvar _ := e then return .var (fvarName e)
  if let .letE n ty val body _ := e then
    let value ← lower val external fuel
    return ← withLocalDeclD n ty fun v => do
      return .bind (fvarName v) value (← lower (body.instantiate1 v) external fuel)
  let some name := e.getAppFn.constName? | throwError "unsupported arithmetic expression {e}"
  let key := name.toString
  let args := e.getAppArgs
  let lowerArgs (n : Nat) := (lastArgs args n).mapM fun x => lower x external fuel
  if external.contains name then
    return .call key (← args.mapM fun x => lower x external fuel)
  if key == "OfNat.ofNat" then
    let _ ← scalarType e
    return ← lower args[1]! external fuel
  if key == "OfScientific.ofScientific" then
    let _ ← scalarType e
    let as := lastArgs args 3
    let n ← lower as[0]! external fuel
    let power := Expr.op "pow" #[.int 10, ← lower as[2]! external fuel]
    return .op (if isName as[1]! "Bool.true" then "div" else "mul") #[n, power]
  if ["Nat.cast", "NatCast.natCast", "Int.cast", "IntCast.intCast", "Rat.cast", "RatCast.ratCast",
      "Int.ofNat", "Complex.ofReal", "Subtype.val", "PNat.val"].contains key then
    return ← lower args.back! external fuel
  if key == "ite" then
    let as := lastArgs args 4
    return .branch (← lower as[0]! external fuel) (← lower as[2]! external fuel) (← lower as[3]! external fuel)
  if key == "And" || key == "Or" then
    let as ← lowerArgs 2
    return if key == "And" then .branch as[0]! as[1]! (.int 0) else .branch as[0]! (.int 1) as[1]!
  if key == "Not" then return .branch (← lower args.back! external fuel) (.int 0) (.int 1)
  if key == "Finset.sum" || key == "Finset.prod" then
    let as := lastArgs args 2
    return ← lowerFold (key == "Finset.prod") as[0]! as[1]! external fuel
  if key == "intervalIntegral" then
    let as := lastArgs args 4
    let measure := as[3]!
    unless isName measure "MeasureTheory.MeasureSpace.volume" &&
        (measure.getAppArgs.back?).any (isName · "Real.measureSpace") do
      throwError "expected the standard measure on the real numbers"
    let lo ← lower as[1]! external fuel
    let hi ← lower as[2]! external fuel
    return ← lambdaTelescope as[0]! fun xs body => do
      let #[x] := xs | throwError "expected one integration variable"
      return .integral (fvarName x) lo hi (← lower body external fuel)
  if key == "tsum" then
    let as := lastArgs args 2
    unless isName args[1]! "Nat" && isName as[1]! "SummationFilter.unconditional" do
      throwError "unsupported infinite summation domain"
    return ← lambdaTelescope as[0]! fun xs body => do
      let #[x] := xs | throwError "expected one summation variable"
      return (← lower body external fuel).sumFrom (fvarName x) (.int 0)
  if key == "GenExpr.Funcs.hypergeom" then
    let some upper := listElements args[0]! | throwError "expected explicit upper parameters"
    let some lowerParams := listElements args[1]! | throwError "expected explicit lower parameters"
    let as ← ((upper ++ lowerParams).push args[2]!).mapM (fun x => lower x external fuel)
    return .op s!"hypergeom/{upper.size}/{lowerParams.size}" as
  if key == "Nat.nth" && isName args[0]! "Nat.Prime" then
    let index ← lower args.back! external fuel
    return .op "prime" #[.op "add" #[index, .int 1]]
  if key == "Fintype.card" && isName args[0]! "Nat.Partition" then
    return .op "partition" #[← lower args[0]!.getAppArgs.back! external fuel]
  if key == "Polynomial.eval" then
    let as := lastArgs args 2
    let polynomial := as[1]!
    let kind := polynomial.getAppFn.constName?.map (·.toString)
    let op := match kind with
      | some "Polynomial.Chebyshev.T" => some "chebyshevT"
      | some "Polynomial.Chebyshev.U" => some "chebyshevU"
      | some "Polynomial.bernoulli" => some "bernoulliPoly"
      | some "ascPochhammer" => some "pochhammer"
      | some "descPochhammer" => some "descPochhammer"
      | _ => none
    if let some op := op then
      let degree ← lower polynomial.getAppArgs.back! external fuel
      let value ← lower as[0]! external fuel
      if op.endsWith "ochhammer" then return .op op #[value, degree]
      return .op op #[degree, value]
  if key == "Polynomial.coeff" && isName args[args.size - 2]! "descPochhammer" then
    let polynomial := args[args.size - 2]!
    let as := polynomial.getAppArgs
    if isName as[0]! "Int" then
      return .op "stirlingSigned" #[← lower as.back! external fuel, ← lower args.back! external fuel]
  if key == "HSub.hSub" || key == "HDiv.hDiv" || key == "HPow.hPow" then
    let as := lastArgs args 2
    let lhs ← scalarType as[0]!
    let rhs ← scalarType as[1]!
    let _ ← scalarType e
    let op := if key == "HSub.hSub" then (if isName lhs "Nat" then "natSub" else "sub")
      else if key == "HDiv.hDiv" then (if isName lhs "Nat" || isName lhs "Int" then "ediv" else "div")
      else if realType rhs then "realPow" else "pow"
    return .op op (← lowerArgs 2)
  if key == "DFunLike.coe" then
    for a in args do
      let some f := a.getAppFn.constName? | continue
      let some (op, count) := keyForArithmeticFunction f.toString | continue
      let params := a.getAppArgs.push args.back!
      if params.size == count then
        return .op op (← params.mapM fun x => lower x external fuel)
  let simple : Array (String × String × Nat) := #[
    ("HAdd.hAdd", "add", 2), ("HMul.hMul", "mul", 2), ("HMod.hMod", "mod", 2),
    ("Neg.neg", "neg", 1), ("Inv.inv", "inv", 1), ("abs", "abs", 1), ("norm", "abs", 1),
    ("Norm.norm", "abs", 1), ("star", "conj", 1), ("Star.star", "conj", 1),
    ("min", "min", 2), ("max", "max", 2), ("Min.min", "min", 2), ("Max.max", "max", 2),
    ("Eq", "eq", 2), ("LT.lt", "lt", 2), ("LE.le", "le", 2)]
  if let some (_, op, n) := simple.find? (·.1 == key) then
    for x in lastArgs args n do
      let _ ← scalarType x
    let as ← lowerArgs n
    if op == "inv" then return .op "div" #[.int 1, as[0]!]
    return .op op as
  if let some (_, op, n) := known.find? (·.1 == key) then
    let as ← lowerArgs n
    if op == "succ" then return .op "add" #[as[0]!, .int 1]
    let out := Expr.op op as
    return if realType (← whnf (← inferType e)) then .op "realOnly" #[out] else out
  if let some unfolded ← unfoldDefinition? e true then
    return ← lower unfolded external fuel
  throwError "unsupported Lean operation {name}"

private meta partial def lowerFold (product : Bool) (indices body : Lean.Expr)
    (external : Array Name) (fuel : Nat) : MetaM Expr :=
  lambdaTelescope body fun xs e => do
    let some x := xs[0]? | throwError "sum or product needs a function of its index"
    let name := fvarName x
    let code ← lower e external fuel
    let as := indices.getAppArgs
    if isName indices "Finset.range" then
      return .range product name (.int 0) (← lower as.back! external fuel) code
    if isName indices "Finset.Icc" || isName indices "Finset.Ico" then
      let bounds := lastArgs as 2
      let lo ← lower bounds[0]! external fuel
      let hi ← lower bounds[1]! external fuel
      let stop := if isName indices "Finset.Icc" then Expr.op "add" #[hi, .int 1] else hi
      return .range product name lo stop code
    if isName indices "Nat.divisors" then
      return .divisors product name (← lower as.back! external fuel) code
    throwError "unsupported set of indices {indices}"

end

/-- Compile a typed Lean expression. Leading lambdas become arguments to the numerical check.
Opaque or unsupported operations stop the check instead of supplying invented values. -/
public meta def compile (term : Lean.Expr) (external : Array Name := #[]) : MetaM Program := do
  let term ← instantiateMVars term
  lambdaTelescope term fun xs body => do
    return { entry := ⟨"formula", xs.map fvarName, ← lower body external 128⟩ }

/-- Compile the stored body of a named definition, including a noncomputable definition. -/
public meta def compileDefinition (name : Name) (external : Array Name := #[]) : MetaM Program := do
  let some (.defnInfo d) := (← getEnv).find? name | throwError "no definition body for {name}"
  compile d.value external

/-- Elaborate source syntax in the calling Lean environment and compile the result. -/
public meta def compileSyntax (term : Syntax) (expectedType : Option Lean.Expr := none)
    (external : Array Name := #[]) : TermElabM Program := do
  let e ← Term.elabTerm term expectedType
  Term.synthesizeSyntheticMVarsNoPostponing
  compile e external

syntax (name := realArithmeticCheck) "#real_arithmetic " term " => " term : command

elab_rules : command
  | `(#real_arithmetic $formula:term => $answer:term) => liftTermElabM do
    let p ← compileSyntax formula
    let q ← compileSyntax answer (some (mkConst ``Int))
    match q.evaluate #[] with
    | .ok value =>
      let some n := value.toInt? | throwError "expected result must be an integer"
      match p.check #[] n with
      | .pass => logInfo m!"RealArithmetic verified {n}"
      | .mismatch got => throwError "RealArithmetic mismatch, expected {n}, got {repr got}"
      | .unknown reason => throwError "RealArithmetic could not verify this value: {reason}"
    | .error reason => throwError "invalid expected result: {reason}"

end RealArithmetic
