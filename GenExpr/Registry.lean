module
public import GenExpr.Ast
public meta import GenExpr.Ast

/-!
The catalogue of Lean terms a surface name can stand for.

Every callable thing — arithmetic operators, library functions, constants, user-supplied
functions, auxiliary definitions found in the text, and the goal itself when it recurses — is a
list of `Alt`s. One mechanism then covers typing, rendering, imports and computability.

The one distinction that matters is `transparent`:

* **transparent** alternatives are the arithmetic operators. They are usable only when their
  result type is exactly the context type, and their result is never cast. This is what keeps
  `(n - 2) * 2^(2n-1)` at `ℚ` from becoming `↑(n - 2 : ℕ) * …` — the subtraction is elaborated
  *at* `ℚ` and the cast lands on the leaf `n` instead;
* **opaque** alternatives are everything else. They are usable when their result type is at most
  the context type, and the cast is placed on their result.

Casts therefore only ever appear on leaves and on opaque results, which is what keeps the search
space small and the output readable.
-/

namespace GenExpr
public section

/-- One Lean term a surface name can denote, with everything needed to type and print it. -/
structure Alt where
  /-- Surface name: `sqrt`, `+`, `^`, `A000045`. -/
  key : String
  /-- Rendering template with `{0}`, `{1}` … placeholders. -/
  template : String
  params : Array Ty
  result : Ty
  /-- Arithmetic operator: usable only at its exact result type, never cast. -/
  transparent : Bool := false
  /-- Whether the term can be evaluated, as opposed to merely elaborated. -/
  computable : Bool := true
  imports : Array String := #[]
  opens : Array String := #[]
  /-- Precedence of the rendered form. -/
  prec : Nat := 1024
  /-- Precedence context for each argument. -/
  argPrec : Array Nat := #[]
  /-- Tie-breaker between alternatives with the same types. -/
  bias : Nat := 0
  /-- Operation used by the shared arithmetic checker, when it differs from the spelling. -/
  checkOp : String := ""
deriving Inhabited, Repr, BEq

namespace Alt

def arity (a : Alt) : Nat := a.params.size

/-- Cheaper alternatives are tried first: lower in the numeric tower, evaluable, less exotic. -/
def cost (a : Alt) : Nat :=
  a.result.level + (if a.computable then 0 else 4) + a.bias

end Alt

structure Registry where
  alts : Array Alt := #[]
deriving Inhabited

namespace Registry

def find (r : Registry) (key : String) (arity : Nat) : Array Alt :=
  r.alts.filter fun a => a.key == key && a.arity == arity

def names (r : Registry) : Array String :=
  r.alts.foldl (fun acc a => if acc.contains a.key then acc else acc.push a.key) #[]

/-- Names usable without arguments, such as `pi` and `e`. -/
def constants (r : Registry) : Array String :=
  r.alts.foldl (fun acc a => if a.arity == 0 && !acc.contains a.key then acc.push a.key else acc)
    #[]

def add (r : Registry) (a : Alt) : Registry := { r with alts := r.alts.push a }

/-- User alternatives are appended, so a custom `sqrt` competes with the built-in ones; keys in
`remove` drop the built-ins entirely. -/
def merge (r : Registry) (custom : Array Alt) (remove : Array String := #[]) : Registry :=
  { alts := (r.alts.filter fun a => !remove.contains a.key) ++ custom }

end Registry

namespace Builtins

private def tower : List Ty := [.nat, .int, .rat, .real, .complex]

private def arith (key template : String) (t : Ty) (prec : Nat) (argPrec : Array Nat) : Alt :=
  { key, template, params := #[t, t], result := t, transparent := true,
    computable := t.isComputable, prec, argPrec }

/-- `+ - * / % ^` and unary minus, one row per type. -/
def arithmetic : Array Alt := Id.run do
  let mut out : Array Alt := #[]
  for t in tower do
    out := out.push (arith "+" "{0} + {1}" t 65 #[65, 66])
    out := out.push (arith "-" "{0} - {1}" t 65 #[65, 66])
    out := out.push (arith "*" "{0} * {1}" t 70 #[70, 71])
    out := out.push (arith "/" "{0} / {1}" t 70 #[70, 71])
    -- `Monoid.npow`: any base with a natural exponent.
    out := out.push
      { key := "^", template := "{0} ^ {1}", params := #[t, .nat], result := t,
        transparent := true, computable := t.isComputable, prec := 75, argPrec := #[76, 75] }
    if t != .nat then
      out := out.push
        { key := "neg", template := "-{0}", params := #[t], result := t, transparent := true,
          computable := t.isComputable, prec := 75, argPrec := #[75] }
  for t in [Ty.nat, .int] do
    out := out.push (arith "%" "{0} % {1}" t 70 #[70, 71])
  -- `zpow`: a negative exponent needs a field. This is what makes `2^(2n-1)` work at `ℚ`, and
  -- with it sequences whose closed form passes through negative powers.
  for t in [Ty.rat, .real, .complex] do
    out := out.push
      { key := "^", template := "{0} ^ {1}", params := #[t, .int], result := t,
        transparent := true, computable := t.isComputable, bias := 1, prec := 75,
        argPrec := #[76, 75], imports := #["Mathlib.Algebra.Field.Rat"] }
  out := out.push
    { key := "^", template := "{0} ^ {1}", params := #[.real, .real], result := .real,
      transparent := true, computable := false, bias := 2, prec := 75, argPrec := #[76, 75],
      imports := #["Mathlib.Analysis.SpecialFunctions.Pow.Real"] }
  return out

private def fn (key template : String) (params : Array Ty) (result : Ty)
    (computable := true) (imports : Array String := #[]) (bias := 0) (checkOp := "") : Alt :=
  -- 1023 rather than 1024: an application used as another application's argument needs
  -- parentheses, so its own precedence must sit just below the argument context.
  { key, template, params, result, computable, imports, bias, checkOp, prec := 1023,
    argPrec := Array.replicate params.size 1024 }

private def bracket (key template : String) (params : Array Ty) (result : Ty)
    (computable := true) (imports : Array String := #[]) (bias := 0) (checkOp := "") : Alt :=
  { key, template, params, result, computable, imports, bias, checkOp, prec := 1024,
    argPrec := Array.replicate params.size 0 }

def functions : Array Alt := #[
  fn "sqrt" "Nat.sqrt {0}" #[.nat] .nat,
  fn "sqrt" "Int.sqrt {0}" #[.int] .int (imports := #["Mathlib.Data.Int.Sqrt"]),
  fn "sqrt" "Real.sqrt {0}" #[.real] .real (computable := false)
    (imports := #["Mathlib.Analysis.Real.Sqrt"]),

  -- `|n-1|` at `ℕ` goes through `Int.natAbs`, which is why an opaque result may sit below its
  -- context type.
  bracket "abs" "{0}" #[.nat] .nat,
  bracket "abs" "({0}).natAbs" #[.int] .nat,
  bracket "abs" "|{0}|" #[.int] .int (bias := 1)
    (imports := #["Mathlib.Algebra.Order.Group.Int", "Mathlib.Algebra.Order.Group.Unbundled.Abs"]),
  bracket "abs" "|{0}|" #[.real] .real (computable := false) (bias := 1)
    (imports := #["Mathlib.Algebra.Order.Group.Unbundled.Abs"]),

  bracket "floor" "{0}" #[.nat] .nat,
  bracket "floor" "{0}" #[.int] .int,
  bracket "floor" "⌊{0}⌋₊" #[.rat] .nat (imports := #["Mathlib.Data.Rat.Floor"]),
  bracket "floor" "⌊{0}⌋" #[.rat] .int (imports := #["Mathlib.Data.Rat.Floor"]) (bias := 1),
  bracket "floor" "⌊{0}⌋₊" #[.real] .nat (computable := false)
    (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  bracket "ceiling" "⌈{0}⌉₊" #[.rat] .nat (imports := #["Mathlib.Data.Rat.Floor"]),
  bracket "ceiling" "⌈{0}⌉" #[.rat] .int (imports := #["Mathlib.Data.Rat.Floor"]) (bias := 1),

  fn "!" "Nat.factorial {0}" #[.nat] .nat (imports := #["Mathlib.Data.Nat.Factorial.Basic"]),
  fn "!!" "Nat.doubleFactorial {0}" #[.nat] .nat
    (imports := #["Mathlib.Data.Nat.Factorial.DoubleFactorial"]),

  fn "binomial" "Nat.choose {0} {1}" #[.nat, .nat] .nat
    (imports := #["Mathlib.Data.Nat.Choose.Basic"]),
  fn "C" "Nat.choose {0} {1}" #[.nat, .nat] .nat
    (imports := #["Mathlib.Data.Nat.Choose.Basic"]),
  fn "gcd" "Nat.gcd {0} {1}" #[.nat, .nat] .nat,
  fn "lcm" "Nat.lcm {0} {1}" #[.nat, .nat] .nat,
  fn "gcd" "Int.gcd {0} {1}" #[.int, .int] .nat (bias := 1),
  fn "min" "min {0} {1}" #[.nat, .nat] .nat,
  fn "max" "max {0} {1}" #[.nat, .nat] .nat,
  fn "min" "min {0} {1}" #[.int, .int] .int,
  fn "max" "max {0} {1}" #[.int, .int] .int,

  -- A subscript is the first argument, so `log_2(n)` and `log(2, n)` reach the same rows.
  fn "log" "Nat.log {0} {1}" #[.nat, .nat] .nat (imports := #["Mathlib.Data.Nat.Log"]),
  fn "log" "Real.logb {0} {1}" #[.real, .real] .real (computable := false)
    (imports := #["Mathlib.Analysis.SpecialFunctions.Log.Base"]),
  fn "log" "Real.log {0}" #[.real] .real (computable := false)
    (imports := #["Mathlib.Analysis.SpecialFunctions.Log.Basic"]),
  fn "ln" "Real.log {0}" #[.real] .real (computable := false)
    (imports := #["Mathlib.Analysis.SpecialFunctions.Log.Basic"]),
  fn "exp" "Real.exp {0}" #[.real] .real (computable := false)
    (imports := #["Mathlib.Analysis.SpecialFunctions.Exp"]),
  fn "sin" "Real.sin {0}" #[.real] .real (computable := false)
    (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"]),
  fn "cos" "Real.cos {0}" #[.real] .real (computable := false)
    (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"]),
  fn "tan" "Real.tan {0}" #[.real] .real (computable := false)
    (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"]),

  fn "fibonacci" "Nat.fib {0}" #[.nat] .nat (imports := #["Mathlib.Data.Nat.Fib.Basic"]),
  fn "phi" "Nat.totient {0}" #[.nat] .nat (imports := #["Mathlib.Data.Nat.Totient"]),
  fn "totient" "Nat.totient {0}" #[.nat] .nat (imports := #["Mathlib.Data.Nat.Totient"]),

  -- Arity tells `pi` the constant from `pi(x)` the prime-counting function.
  fn "pi" "Real.pi" #[] .real (computable := false)
    (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"]),
  fn "pi" "Nat.primeCounting {0}" #[.nat] .nat
    (imports := #["Mathlib.NumberTheory.PrimeCounting"]),
  fn "e" "Real.exp 1" #[] .real (computable := false)
    (imports := #["Mathlib.Analysis.SpecialFunctions.Exp"]),
  fn "i" "Complex.I" #[] .complex (computable := false)
    (imports := #["Mathlib.Data.Complex.Basic"])
]

/-- Applied at the root only, when nothing produces the requested type directly. -/
def narrowings : Array Alt := #[
  bracket "narrow" "({0}).toNat" #[.int] .nat,
  bracket "narrow" "⌊{0}⌋₊" #[.rat] .nat (imports := #["Mathlib.Data.Rat.Floor"]),
  bracket "narrow" "⌊{0}⌋" #[.rat] .int (imports := #["Mathlib.Data.Rat.Floor"]),
  bracket "narrow" "⌊{0}⌋₊" #[.real] .nat (computable := false)
    (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  bracket "narrow" "⌊{0}⌋" #[.real] .int (computable := false)
    (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"])
]


/-- Additional names and input types. The checking operation is independent of the spelling. -/
def additionalFunctions : Array Alt := #[
  fn "prime" "GenExpr.Functions.prime {0}" #[.nat] .nat (computable := false)
    (checkOp := "prime") (imports := #["GenExpr.Functions"]),
  fn "Prime" "GenExpr.Functions.prime {0}" #[.nat] .nat (computable := false)
    (checkOp := "prime") (imports := #["GenExpr.Functions"]),
  fn "nextprime" "GenExpr.Functions.nextprime {0}" #[.nat] .nat (computable := false)
    (checkOp := "nextprime") (imports := #["GenExpr.Functions"]),
  fn "nextPrime" "GenExpr.Functions.nextprime {0}" #[.nat] .nat (computable := false)
    (checkOp := "nextprime") (imports := #["GenExpr.Functions"]),
  fn "primepi" "Nat.primeCounting {0}" #[.nat] .nat
    (checkOp := "primeCount") (imports := #["Mathlib.NumberTheory.PrimeCounting"]),
  fn "PrimePi" "Nat.primeCounting {0}" #[.nat] .nat
    (checkOp := "primeCount") (imports := #["Mathlib.NumberTheory.PrimeCounting"]),
  fn "mu" "ArithmeticFunction.moebius {0}" #[.nat] .int
    (checkOp := "mu") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Moebius"]),
  fn "moebius" "ArithmeticFunction.moebius {0}" #[.nat] .int
    (checkOp := "mu") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Moebius"]),
  fn "mobius" "ArithmeticFunction.moebius {0}" #[.nat] .int
    (checkOp := "mu") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Moebius"]),
  fn "MoebiusMu" "ArithmeticFunction.moebius {0}" #[.nat] .int
    (checkOp := "mu") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Moebius"]),
  fn "sigma" "ArithmeticFunction.sigma 1 {0}" #[.nat] .nat
    (checkOp := "sigma1") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "Sigma" "ArithmeticFunction.sigma 1 {0}" #[.nat] .nat
    (checkOp := "sigma1") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "sigma" "ArithmeticFunction.sigma {0} {1}" #[.nat, .nat] .nat
    (checkOp := "sigma") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "sigma_k" "ArithmeticFunction.sigma {0} {1}" #[.nat, .nat] .nat
    (checkOp := "sigma") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "DivisorSigma" "ArithmeticFunction.sigma {0} {1}" #[.nat, .nat] .nat
    (checkOp := "sigma") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "tau" "ArithmeticFunction.sigma 0 {0}" #[.nat] .nat
    (checkOp := "tau") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "DivisorCount" "ArithmeticFunction.sigma 0 {0}" #[.nat] .nat
    (checkOp := "tau") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "omega" "ArithmeticFunction.cardDistinctFactors {0}" #[.nat] .nat
    (checkOp := "omega") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "PrimeNu" "ArithmeticFunction.cardDistinctFactors {0}" #[.nat] .nat
    (checkOp := "omega") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "Omega" "ArithmeticFunction.cardFactors {0}" #[.nat] .nat
    (checkOp := "bigOmega") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "bigomega" "ArithmeticFunction.cardFactors {0}" #[.nat] .nat
    (checkOp := "bigOmega") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "PrimeOmega" "ArithmeticFunction.cardFactors {0}" #[.nat] .nat
    (checkOp := "bigOmega") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Misc"]),
  fn "liouville" "ArithmeticFunction.liouville {0}" #[.nat] .int
    (checkOp := "liouville") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Liouville"]),
  fn "carmichael" "ArithmeticFunction.carmichael {0}" #[.nat] .nat (computable := false)
    (checkOp := "carmichael") (imports := #["Mathlib.NumberTheory.ArithmeticFunction.Carmichael"]),
  fn "valuation" "Nat.factorization {0} {1}" #[.nat, .nat] .nat
    (checkOp := "valuation") (imports := #["Mathlib.Data.Nat.Factorization.Defs"]),
  fn "Jacobi" "jacobiSym {0} {1}" #[.int, .nat] .int
    (checkOp := "jacobi") (imports := #["Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol"]),
  fn "jacobiSymbol" "jacobiSym {0} {1}" #[.int, .nat] .int
    (checkOp := "jacobi") (imports := #["Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol"]),
  fn "Bell" "Nat.bell {0}" #[.nat] .nat
    (checkOp := "bell") (imports := #["Mathlib.Combinatorics.Enumerative.Bell"]),
  fn "bell" "Nat.bell {0}" #[.nat] .nat
    (checkOp := "bell") (imports := #["Mathlib.Combinatorics.Enumerative.Bell"]),
  fn "Stirling1" "GenExpr.Functions.Stirling1 {0} {1}" #[.nat, .nat] .int (computable := false)
    (checkOp := "stirlingSigned") (imports := #["GenExpr.Functions"]),
  fn "StirlingS1" "GenExpr.Functions.Stirling1 {0} {1}" #[.nat, .nat] .int (computable := false)
    (checkOp := "stirlingSigned") (imports := #["GenExpr.Functions"]),
  fn "UnsignedStirling1" "Nat.stirlingFirst {0} {1}" #[.nat, .nat] .nat
    (checkOp := "stirlingFirst") (imports := #["Mathlib.Combinatorics.Enumerative.Stirling"]),
  fn "Stirling2" "Nat.stirlingSecond {0} {1}" #[.nat, .nat] .nat
    (checkOp := "stirlingSecond") (imports := #["Mathlib.Combinatorics.Enumerative.Stirling"]),
  fn "StirlingS2" "Nat.stirlingSecond {0} {1}" #[.nat, .nat] .nat
    (checkOp := "stirlingSecond") (imports := #["Mathlib.Combinatorics.Enumerative.Stirling"]),
  fn "Catalan" "catalan {0}" #[.nat] .nat
    (checkOp := "catalan") (imports := #["Mathlib.Combinatorics.Enumerative.Catalan.Basic"]),
  fn "catalan" "catalan {0}" #[.nat] .nat
    (checkOp := "catalan") (imports := #["Mathlib.Combinatorics.Enumerative.Catalan.Basic"]),
  fn "CatalanNumber" "catalan {0}" #[.nat] .nat
    (checkOp := "catalan") (imports := #["Mathlib.Combinatorics.Enumerative.Catalan.Basic"]),
  fn "Fibonacci" "Nat.fib {0}" #[.nat] .nat
    (checkOp := "fib") (imports := #["Mathlib.Data.Nat.Fib.Basic"]),
  fn "fib" "Nat.fib {0}" #[.nat] .nat
    (checkOp := "fib") (imports := #["Mathlib.Data.Nat.Fib.Basic"]),
  fn "Bernoulli" "bernoulli {0}" #[.nat] .rat (computable := false)
    (checkOp := "bernoulli") (imports := #["Mathlib.NumberTheory.Bernoulli"]),
  fn "BernoulliB" "bernoulli {0}" #[.nat] .rat (computable := false)
    (checkOp := "bernoulli") (imports := #["Mathlib.NumberTheory.Bernoulli"]),
  fn "bernoulli" "bernoulli {0}" #[.nat] .rat (computable := false)
    (checkOp := "bernoulli") (imports := #["Mathlib.NumberTheory.Bernoulli"]),
  fn "Bernoulli" "GenExpr.Functions.Polynomials.Bernoulli {0} {1}" #[.nat, .rat] .rat (computable := false)
    (checkOp := "bernoulliPoly") (imports := #["GenExpr.Functions"]),
  fn "BernoulliB" "GenExpr.Functions.Polynomials.Bernoulli {0} {1}" #[.nat, .rat] .rat (computable := false)
    (checkOp := "bernoulliPoly") (imports := #["GenExpr.Functions"]),
  fn "bernoulli" "GenExpr.Functions.Polynomials.Bernoulli {0} {1}" #[.nat, .rat] .rat (computable := false)
    (checkOp := "bernoulliPoly") (imports := #["GenExpr.Functions"]),
  fn "HarmonicNumber" "harmonic {0}" #[.nat] .rat
    (checkOp := "harmonic") (imports := #["Mathlib.NumberTheory.Harmonic.Defs"]),
  fn "harmonic" "harmonic {0}" #[.nat] .rat
    (checkOp := "harmonic") (imports := #["Mathlib.NumberTheory.Harmonic.Defs"]),
  bracket "numerator" "({0}).num" #[.rat] .int
    (checkOp := "num"),
  bracket "numer" "({0}).num" #[.rat] .int
    (checkOp := "num"),
  bracket "denominator" "({0}).den" #[.rat] .nat
    (checkOp := "den"),
  bracket "denom" "({0}).den" #[.rat] .nat
    (checkOp := "den"),
  fn "RisingFactorial" "Nat.ascFactorial {0} {1}" #[.nat, .nat] .nat
    (checkOp := "rising") (imports := #["Mathlib.Data.Nat.Factorial.Basic"]),
  fn "FallingFactorial" "Nat.descFactorial {0} {1}" #[.nat, .nat] .nat
    (checkOp := "falling") (imports := #["Mathlib.Data.Nat.Factorial.Basic"]),
  fn "binomial" "Ring.choose {0} {1}" #[.int, .nat] .int
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial"]),
  fn "binom" "Ring.choose {0} {1}" #[.int, .nat] .int
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial"]),
  fn "Binomial" "Ring.choose {0} {1}" #[.int, .nat] .int
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial"]),
  fn "C" "Ring.choose {0} {1}" #[.int, .nat] .int
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial"]),
  fn "binomial" "Ring.choose {0} {1}" #[.rat, .nat] .rat (computable := false)
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial", "Mathlib.Algebra.Field.Rat"]),
  fn "binom" "Ring.choose {0} {1}" #[.rat, .nat] .rat (computable := false)
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial", "Mathlib.Algebra.Field.Rat"]),
  fn "Binomial" "Ring.choose {0} {1}" #[.rat, .nat] .rat (computable := false)
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial", "Mathlib.Algebra.Field.Rat"]),
  fn "C" "Ring.choose {0} {1}" #[.rat, .nat] .rat (computable := false)
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial", "Mathlib.Algebra.Field.Rat"]),
  fn "binomial" "Ring.choose {0} {1}" #[.real, .nat] .real (computable := false)
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial"]),
  fn "binom" "Ring.choose {0} {1}" #[.real, .nat] .real (computable := false)
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial"]),
  fn "Binomial" "Ring.choose {0} {1}" #[.real, .nat] .real (computable := false)
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial"]),
  fn "C" "Ring.choose {0} {1}" #[.real, .nat] .real (computable := false)
    (checkOp := "ringChoose") (imports := #["Mathlib.RingTheory.Binomial"]),
  fn "round" "round {0}" #[.rat] .int
    (checkOp := "round") (imports := #["Mathlib.Algebra.Order.Round", "Mathlib.Data.Rat.Floor"]),
  fn "fract" "Int.fract {0}" #[.rat] .rat
    (checkOp := "fract") (imports := #["Mathlib.Data.Rat.Floor"]),
  fn "frac" "Int.fract {0}" #[.rat] .rat
    (checkOp := "fract") (imports := #["Mathlib.Data.Rat.Floor"]),
  fn "round" "round {0}" #[.real] .int (computable := false)
    (checkOp := "round")
    (imports := #["Mathlib.Algebra.Order.Round", "Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  fn "fract" "Int.fract {0}" #[.real] .real (computable := false)
    (checkOp := "fract") (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  fn "frac" "Int.fract {0}" #[.real] .real (computable := false)
    (checkOp := "fract") (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  fn "sign" "Int.sign {0}" #[.int] .int
    (checkOp := "sign"),
  fn "sgn" "Int.sign {0}" #[.int] .int
    (checkOp := "sign"),
  fn "sign" "Real.sign {0}" #[.real] .real (computable := false)
    (checkOp := "sign") (imports := #["Mathlib.Basic.Real.Sign"]),
  fn "sgn" "Real.sign {0}" #[.real] .real (computable := false)
    (checkOp := "sign") (imports := #["Mathlib.Basic.Real.Sign"]),
  bracket "abs" "|{0}|" #[.rat] .rat
    (checkOp := "abs")
    (imports := #["Mathlib.Data.Rat.Floor", "Mathlib.Algebra.Order.Group.Unbundled.Abs"]),
  bracket "floor" "⌊{0}⌋" #[.real] .int (computable := false)
    (checkOp := "floor") (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  bracket "ceiling" "⌈{0}⌉" #[.real] .int (computable := false)
    (checkOp := "ceil") (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  bracket "ceil" "⌈{0}⌉" #[.real] .int (computable := false)
    (checkOp := "ceil") (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  bracket "ceiling" "⌈{0}⌉₊" #[.real] .nat (computable := false)
    (checkOp := "natCeil") (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  bracket "ceil" "⌈{0}⌉₊" #[.real] .nat (computable := false)
    (checkOp := "natCeil") (imports := #["Mathlib.Algebra.Order.Archimedean.Real.Basic"]),
  fn "arcsin" "Real.arcsin {0}" #[.real] .real (computable := false)
    (checkOp := "asin") (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse"]),
  fn "asin" "Real.arcsin {0}" #[.real] .real (computable := false)
    (checkOp := "asin") (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse"]),
  fn "arccos" "Real.arccos {0}" #[.real] .real (computable := false)
    (checkOp := "acos") (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse"]),
  fn "acos" "Real.arccos {0}" #[.real] .real (computable := false)
    (checkOp := "acos") (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse"]),
  fn "arctan" "Real.arctan {0}" #[.real] .real (computable := false)
    (checkOp := "atan") (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan"]),
  fn "atan" "Real.arctan {0}" #[.real] .real (computable := false)
    (checkOp := "atan") (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan"]),
  fn "arsinh" "Real.arsinh {0}" #[.real] .real (computable := false)
    (checkOp := "asinh") (imports := #["Mathlib.Analysis.SpecialFunctions.Arsinh"]),
  fn "asinh" "Real.arsinh {0}" #[.real] .real (computable := false)
    (checkOp := "asinh") (imports := #["Mathlib.Analysis.SpecialFunctions.Arsinh"]),
  fn "arcosh" "Real.arcosh {0}" #[.real] .real (computable := false)
    (checkOp := "acosh") (imports := #["Mathlib.Analysis.SpecialFunctions.Arcosh"]),
  fn "acosh" "Real.arcosh {0}" #[.real] .real (computable := false)
    (checkOp := "acosh") (imports := #["Mathlib.Analysis.SpecialFunctions.Arcosh"]),
  fn "arccosh" "Real.arcosh {0}" #[.real] .real (computable := false)
    (checkOp := "acosh") (imports := #["Mathlib.Analysis.SpecialFunctions.Arcosh"]),
  fn "artanh" "Real.artanh {0}" #[.real] .real (computable := false)
    (checkOp := "atanh") (imports := #["Mathlib.Analysis.SpecialFunctions.Artanh"]),
  fn "atanh" "Real.artanh {0}" #[.real] .real (computable := false)
    (checkOp := "atanh") (imports := #["Mathlib.Analysis.SpecialFunctions.Artanh"]),
  fn "arctanh" "Real.artanh {0}" #[.real] .real (computable := false)
    (checkOp := "atanh") (imports := #["Mathlib.Analysis.SpecialFunctions.Artanh"]),
  fn "sinh" "Real.sinh {0}" #[.real] .real (computable := false)
    (checkOp := "sinh") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  fn "cosh" "Real.cosh {0}" #[.real] .real (computable := false)
    (checkOp := "cosh") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  fn "tanh" "Real.tanh {0}" #[.real] .real (computable := false)
    (checkOp := "tanh") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  bracket "sec" "(Real.cos {0})⁻¹" #[.real] .real (computable := false)
    (checkOp := "sec") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  bracket "csc" "(Real.sin {0})⁻¹" #[.real] .real (computable := false)
    (checkOp := "csc") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  bracket "cot" "(Real.tan {0})⁻¹" #[.real] .real (computable := false)
    (checkOp := "cot") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  bracket "sech" "(Real.cosh {0})⁻¹" #[.real] .real (computable := false)
    (checkOp := "sech") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  bracket "csch" "(Real.sinh {0})⁻¹" #[.real] .real (computable := false)
    (checkOp := "csch") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  bracket "coth" "(Real.tanh {0})⁻¹" #[.real] .real (computable := false)
    (checkOp := "coth") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  fn "Gamma" "Real.Gamma {0}" #[.real] .real (computable := false)
    (checkOp := "realGamma") (imports := #["Mathlib.Analysis.SpecialFunctions.Gamma.Basic"]),
  fn "gamma" "Real.Gamma {0}" #[.real] .real (computable := false)
    (checkOp := "realGamma") (imports := #["Mathlib.Analysis.SpecialFunctions.Gamma.Basic"]),
  fn "Gamma" "Complex.Gamma {0}" #[.complex] .complex (computable := false)
    (checkOp := "gamma") (imports := #["Mathlib.Analysis.SpecialFunctions.Gamma.Basic"]),
  fn "gamma" "Complex.Gamma {0}" #[.complex] .complex (computable := false)
    (checkOp := "gamma") (imports := #["Mathlib.Analysis.SpecialFunctions.Gamma.Basic"]),
  bracket "EulerGamma" "Real.eulerMascheroniConstant" #[] .real (computable := false)
    (checkOp := "EulerGamma") (imports := #["Mathlib.NumberTheory.Harmonic.EulerMascheroni"]),
  bracket "Pi" "Real.pi" #[] .real (computable := false)
    (checkOp := "pi") (imports := #["Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic"]),
  bracket "I" "Complex.I" #[] .complex (computable := false)
    (checkOp := "i") (imports := #["Mathlib.Data.Complex.Basic"]),
  fn "exp" "Complex.exp {0}" #[.complex] .complex (computable := false)
    (checkOp := "exp") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  fn "log" "Complex.log {0}" #[.complex] .complex (computable := false)
    (checkOp := "log") (imports := #["Mathlib.Analysis.SpecialFunctions.Complex.Log"]),
  fn "sin" "Complex.sin {0}" #[.complex] .complex (computable := false)
    (checkOp := "sin") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  fn "cos" "Complex.cos {0}" #[.complex] .complex (computable := false)
    (checkOp := "cos") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  fn "tan" "Complex.tan {0}" #[.complex] .complex (computable := false)
    (checkOp := "tan") (imports := #["Mathlib.Analysis.Complex.Trigonometric"]),
  fn "Re" "Complex.re {0}" #[.complex] .real (computable := false)
    (checkOp := "re") (imports := #["Mathlib.Data.Complex.Basic"]),
  fn "re" "Complex.re {0}" #[.complex] .real (computable := false)
    (checkOp := "re") (imports := #["Mathlib.Data.Complex.Basic"]),
  fn "Im" "Complex.im {0}" #[.complex] .real (computable := false)
    (checkOp := "im") (imports := #["Mathlib.Data.Complex.Basic"]),
  fn "im" "Complex.im {0}" #[.complex] .real (computable := false)
    (checkOp := "im") (imports := #["Mathlib.Data.Complex.Basic"]),
  fn "conj" "star {0}" #[.complex] .complex (computable := false)
    (checkOp := "conj") (imports := #["Mathlib.Data.Complex.Basic"]),
  fn "arg" "Complex.arg {0}" #[.complex] .real (computable := false)
    (checkOp := "arg") (imports := #["Mathlib.Analysis.SpecialFunctions.Complex.Arg"]),
  bracket "abs" "‖{0}‖" #[.complex] .real (computable := false)
    (checkOp := "abs") (imports := #["Mathlib.Analysis.Complex.Basic"]),
  fn "sqrt" "GenExpr.Functions.ForComplex.sqrt {0}" #[.complex] .complex (computable := false)
    (checkOp := "sqrt") (imports := #["GenExpr.Functions"]),
  fn "digamma" "Complex.digamma {0}" #[.complex] .complex (computable := false)
    (checkOp := "digamma") (imports := #["Mathlib.Analysis.SpecialFunctions.Gamma.Digamma"]),
  fn "Psi" "Complex.digamma {0}" #[.complex] .complex (computable := false)
    (checkOp := "digamma") (imports := #["Mathlib.Analysis.SpecialFunctions.Gamma.Digamma"]),
  fn "zeta" "riemannZeta {0}" #[.complex] .complex (computable := false)
    (checkOp := "zeta") (imports := #["Mathlib.NumberTheory.LSeries.RiemannZeta"]),
  fn "Zeta" "riemannZeta {0}" #[.complex] .complex (computable := false)
    (checkOp := "zeta") (imports := #["Mathlib.NumberTheory.LSeries.RiemannZeta"]),
  fn "zeta" "GenExpr.Functions.ForReal.zeta {0}" #[.real] .real (computable := false)
    (checkOp := "realZeta") (imports := #["GenExpr.Functions"]),
  fn "Zeta" "GenExpr.Functions.ForReal.zeta {0}" #[.real] .real (computable := false)
    (checkOp := "realZeta") (imports := #["GenExpr.Functions"]),
  fn "2F1" "ordinaryHypergeometric {0} {1} {2} {3}" #[.complex, .complex, .complex, .complex] .complex (computable := false)
    (checkOp := "2F1")
    (imports := #["Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric", "Mathlib.Analysis.Complex.Basic"]),
  fn "BesselJ" "Complex.besselJ {0} {1}" #[.complex, .complex] .complex (computable := false)
    (checkOp := "besselJ") (imports := #["Mathlib.Analysis.SpecialFunctions.Bessel"]),
  fn "partition" "GenExpr.Functions.partition {0}" #[.nat] .nat (computable := false)
    (checkOp := "partition") (imports := #["GenExpr.Functions"]),
  fn "partitions" "GenExpr.Functions.partition {0}" #[.nat] .nat (computable := false)
    (checkOp := "partition") (imports := #["GenExpr.Functions"]),
  fn "Pell" "GenExpr.Functions.Pell {0}" #[.nat] .nat
    (checkOp := "pell") (imports := #["GenExpr.Functions.Discrete"]),
  fn "Lucas" "GenExpr.Functions.Lucas {0}" #[.nat] .nat
    (checkOp := "lucas") (imports := #["GenExpr.Functions.Discrete"]),
  fn "digitSum" "GenExpr.Functions.digitSum {0} {1}" #[.nat, .nat] .nat
    (checkOp := "digitSum") (imports := #["GenExpr.Functions.Discrete"]),
  fn "popcount" "GenExpr.Functions.popcount {0}" #[.nat] .nat
    (checkOp := "popcount") (imports := #["GenExpr.Functions.Discrete"]),
  fn "Pochhammer" "GenExpr.Functions.ForRat.Pochhammer {0} {1}" #[.rat, .nat] .rat (computable := false)
    (checkOp := "pochhammer") (imports := #["GenExpr.Functions"]),
  fn "Pochhammer" "GenExpr.Functions.ForComplex.Pochhammer {0} {1}" #[.complex, .nat] .complex (computable := false)
    (checkOp := "pochhammer") (imports := #["GenExpr.Functions"]),
  fn "FallingFactorial" "GenExpr.Functions.ForRat.FallingFactorial {0} {1}" #[.rat, .nat] .rat (computable := false)
    (checkOp := "descPochhammer") (imports := #["GenExpr.Functions"]),
  fn "ChebyshevT" "GenExpr.Functions.ChebyshevT {0} {1}" #[.int, .real] .real (computable := false)
    (checkOp := "chebyshevT") (imports := #["GenExpr.Functions"]),
  fn "ChebyshevU" "GenExpr.Functions.ChebyshevU {0} {1}" #[.int, .real] .real (computable := false)
    (checkOp := "chebyshevU") (imports := #["GenExpr.Functions"])
]

def hypergeomAlt (upper lower : Nat) : Alt :=
  let args (start count : Nat) :=
    ", ".intercalate ((List.range count).map fun i => "{" ++ toString (start + i) ++ "}")
  let template := "GenExpr.Funcs.hypergeom [" ++ args 0 upper ++ "] [" ++ args upper lower ++
    "] {" ++ toString (upper + lower) ++ "}"
  fn "hypergeom" template (Array.replicate (upper + lower + 1) .rat) .rat
    (computable := false) (checkOp := s!"hypergeom/{upper}/{lower}") (imports := #["GenExpr.Funcs"])

private def oeisFunctions : Array Alt := #[
  fn "LucasL" "GenExpr.Funcs.LucasL {0}" #[.int] .int
    (checkOp := "lucasSigned") (imports := #["GenExpr.Funcs"]),
  fn "DedekindPsi" "GenExpr.Funcs.DedekindPsi {0}" #[.nat] .nat
    (checkOp := "dedekindPsi") (imports := #["GenExpr.Funcs"]),
  fn "subfactorial" "GenExpr.Funcs.subfactorial {0}" #[.nat] .nat
    (checkOp := "subfactorial") (imports := #["GenExpr.Funcs"]),
  fn "primorial" "GenExpr.Funcs.primorial {0}" #[.nat] .nat
    (checkOp := "primorial") (imports := #["GenExpr.Funcs"])]

private def conditionAlts : Array Alt :=
  #[
    { key := "and", template := "{0} ∧ {1}", params := #[.prop, .prop], result := .prop,
      prec := 35, argPrec := #[36, 35] },
    { key := "or", template := "{0} ∨ {1}", params := #[.prop, .prop], result := .prop,
      prec := 30, argPrec := #[31, 30] },
    { key := "iff", template := "{0} ↔ {1}", params := #[.prop, .prop], result := .prop,
      prec := 25, argPrec := #[26, 26] },
    { key := "implies", template := "{0} → {1}", params := #[.prop, .prop], result := .prop,
      prec := 25, argPrec := #[26, 25] },
    { key := "not", template := "¬ {0}", params := #[.prop], result := .prop,
      prec := 40, argPrec := #[40] },
    -- `n in Z` and `for all n` state no restriction on a natural index; `True` is the hypothesis.
    { key := "True", template := "True", params := #[], result := .prop, prec := 1024 },
    fn "isprime" "Nat.Prime {0}" #[.nat] .prop (imports := #["Mathlib.Data.Nat.Prime.Defs"])
  ] ++ (tower.map (fun t =>
    { key := "ite", template := "if {0} then {1} else {2}", params := #[.prop, t, t], result := t,
      transparent := true, computable := t.isComputable, prec := 1, argPrec := #[0, 0, 0] })).toArray

def standard : Registry :=
  { alts := arithmetic ++ functions ++ additionalFunctions ++ oeisFunctions ++ conditionAlts }

/-! ## Propositions

Relations, conjunction and implication are alternatives with result type `prop`. They are built
on demand by `GenExpr.Infer` rather than listed in `standard`, since a relation is never an
operand of arithmetic. -/

/-- The Lean symbol of a relation, and the types it is decidable at. -/
def relSymbol : RelOp → String × List Ty
  | .eq => ("=", [.nat, .int, .rat, .real, .complex])
  | .ne => ("≠", [.nat, .int, .rat, .real, .complex])
  | .lt => ("<", [.nat, .int, .rat, .real])
  | .le => ("≤", [.nat, .int, .rat, .real])
  | .gt => (">", [.nat, .int, .rat, .real])
  | .ge => ("≥", [.nat, .int, .rat, .real])
  | .divides => ("∣", [.nat, .int])

/-- `l op r` with both sides at `t`. -/
def relAlt (op : RelOp) (t : Ty) : Alt :=
  let sym := (relSymbol op).1
  { key := sym, template := "{0} " ++ sym ++ " {1}", params := #[t, t], result := .prop
    computable := t.isComputable, prec := 50, argPrec := #[51, 51] }

def andAlt : Alt :=
  { key := "∧", template := "{0} ∧ {1}", params := #[.prop, .prop], result := .prop
    prec := 35, argPrec := #[36, 35] }

def impAlt : Alt :=
  { key := "→", template := "{0} → {1}", params := #[.prop, .prop], result := .prop
    prec := 25, argPrec := #[26, 25] }

/-- All `n` members equal, written `List.Pairwise` when every member is too long to repeat. -/
def pairwiseAlt (t : Ty) (n : Nat) : Alt :=
  { key := "pairwise"
    template := "List.Pairwise (· = ·) [" ++
      String.intercalate ", " ((List.range n).map fun i => s!"\{{i}}") ++ "]"
    params := Array.replicate n t, result := .prop, computable := t.isComputable
    prec := 1023, argPrec := Array.replicate n 0 }

/-- Modules providing the notation (`ℕ`, `ℚ`, …) and arithmetic instances a type needs. -/
def typeImports : Ty → Array String
  | .nat => #["Mathlib.Data.Nat.Notation"]
  | .int => #["Mathlib.Data.Int.Notation"]
  | .rat => #["Mathlib.Data.Rat.Init"]
  | .real => #["Mathlib.Data.Real.Basic"]
  | .complex => #["Mathlib.Data.Complex.Basic"]
  | _ => #[]

/-- Modules the lowering of an aggregator needs, by kind and by whether it is bounded. -/
def aggImports (kind : AggKind) (bounded divisors : Bool) : Array String :=
  match kind with
  | .integral => #["Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic"]
  | _ =>
    if divisors then #["Mathlib.Algebra.BigOperators.Group.Finset.Defs", "Mathlib.NumberTheory.Divisors"]
    else if bounded then
      #["Mathlib.Algebra.BigOperators.Group.Finset.Defs", "Mathlib.Order.Interval.Finset.Nat"]
    else #["Mathlib.Topology.Algebra.InfiniteSum.Defs", "Mathlib.Topology.Instances.Real.Lemmas"]

/-- Imports shared by the core arithmetic catalogue. Special functions bring their own
imports when a candidate uses them. -/
def computableImports : Array String :=
  let alts := (arithmetic ++ functions ++ narrowings).filter (·.computable)
  let all := (alts.map (·.imports)).flatten ++ typeImports .nat ++ typeImports .int ++
    typeImports .rat ++ aggImports .sum true false ++ aggImports .sum true true
  (all.foldl (fun acc s => if acc.contains s then acc else acc.push s) #[]).qsort (· < ·)

/-- Every import any reading of the standard catalogue can need, including the analysis behind
`∑'`, `∫` and the real functions. Much heavier than `computableImports`. -/
def allImports : Array String :=
  let all := ((standard.alts ++ narrowings).map (·.imports)).flatten ++
    ([Ty.nat, .int, .rat, .real, .complex].map typeImports).toArray.flatten ++
    aggImports .sum true false ++ aggImports .sum true true ++ aggImports .sum false false ++
    aggImports .integral true false
  (all.foldl (fun acc s => if acc.contains s then acc else acc.push s) #[]).qsort (· < ·)

end Builtins

end
end GenExpr
