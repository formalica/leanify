import WolframFuncs.Complex
import WolframFuncs.Int
import WolframFuncs.Nat
import WolframFuncs.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
Lean counterparts of the Wolfram Language functions, and everything a translated Wolfram
statement refers to.

The functions live in one module per carrier type:

* `WolframFuncs.Complex` — namespace `Complex'`: everything whose domain is (or extends to) the
  complex numbers (elementary, special, orthogonal-polynomial, elliptic, q-series and
  number-theoretic functions);
* `WolframFuncs.Int` — namespace `Int'`: functions that only make sense on `ℤ` (rounding,
  divisibility, discrete deltas, permutation signatures, Jacobi/Kronecker symbols, …);
* `WolframFuncs.Nat` — namespace `Nat'`: functions only defined on `ℕ` (`Factorial`,
  `Binomial`, `Fibonacci`, `PartitionsP/Q`, `EulerPhi`, `Prime`, Bell numbers, …);
* `WolframFuncs.Real` — namespace `Real'`: real-line constants and functions not naturally
  extended to `ℂ` (`Catalan`, Heaviside/Dirac distributions, Bessel/Airy zeros, AGM, …).

A statement produced by the Wolfram frontend of `GenExpr` imports this module alone: the
remaining imports provide the binders it may use (`∑`, `∑'`, `∫`, `deriv`, `iteratedDeriv`,
`AnalyticAt`, `Nat.Prime`) and the `ComplexOrder` instances behind comparisons of complex
numbers.
-/
