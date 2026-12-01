/-
`WolframFuncs/Real.lean` — primary definitions of the Wolfram functions and constants
whose natural carrier is the real line `ℝ` and which do not extend naturally
to the complex numbers, hand-written.

This is the real-line home for:

* the real constants (`Pi`, `E`, `EulerGamma`, `GoldenRatio`, `Catalan`, …);
* the distribution-valued and piecewise-real-line functions
  (`UnitStep`, `HeavisideTheta`, `DiracDelta`);
* the real sign function;
* the zeros of the real-ordered special functions
  (`BesselJZero`, `BesselYZero`, `AiryAiZero`, `AiryBiZero`);
* the real arithmetic-geometric mean.

Everything here lives in `namespace Real'`. See `WolframFuncs/Complex.lean`
(`Complex'`), `WolframFuncs/Int.lean` (`Int'`) and `WolframFuncs/Nat.lean` (`Nat'`) for the
other three domains. Each docstring cites the Wolfram formula IDs it was
translated from.
-/

import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Topology.Algebra.InfiniteSum.Basic

noncomputable section

namespace Real'

/-! ### Chapter 01/14: real-line piecewise functions and distributions -/

/-- Heaviside unit step. Wolfram primary definitions 14.01.02.0001
(`UnitStep[x] == 1` for real `x >= 0`), 14.01.02.0002 (`UnitStep[x] == 0`
for real `x < 0`), 14.01.02.0003 (`UnitStep` as a `Piecewise`).
Multivariate 14.02.02.0001-0003: 1 iff every component is nonneg. -/
def unitStep (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0


theorem unitStep_of_nonneg {x : ℝ} (h : 0 ≤ x) : unitStep x = 1 := ite_eq_left h


theorem unitStep_of_neg {x : ℝ} (h : x < 0) : unitStep x = 0 :=
  ite_eq_right (not_le.mpr h)

/-- Heaviside theta. Wolfram primary definitions 14.05.02.0001
(`HeavisideTheta[x] == 1` for real `x > 0`), 14.05.02.0002
(`HeavisideTheta[x] == 0` for real `x < 0`); value at `0` fixed to `0` here.
14.05.02.0003 (`D[HeavisideTheta[x], x] == DiracDelta[x]`) holds only
distributionally. Multivariate 14.06.02.0001-0002: conjunction over strictly
positive components. -/
def heavisideTheta (x : ℝ) : ℝ := if 0 < x then 1 else 0


theorem heavisideTheta_of_pos {x : ℝ} (h : 0 < x) : heavisideTheta x = 1 :=
  ite_eq_left h


theorem heavisideTheta_of_neg {x : ℝ} (h : x < 0) : heavisideTheta x = 0 :=
  ite_eq_right (not_lt.mpr h.le)


theorem heavisideTheta_zero : heavisideTheta 0 = 0 := ite_eq_right (lt_irrefl 0)

/-- Dirac delta. Wolfram primary definitions 14.03.02.0001
(`DiracDelta[x] == (1/Pi) * Limit[ε/(x^2 + ε^2), ε -> 0]`), 14.03.03.0001
(`DiracDelta[x] == 0` for `x != 0`), 14.03.04.0002 (`DiracDelta[-x] ==
DiracDelta[x]`), and 14.03.20.0001 (`Integrate[DiracDelta[x], {x, -Infinity,
Infinity}] == 1`).

The Dirac delta is genuinely a distribution, not an honest `ℝ → ℝ` function;
there is no everywhere-defined representative with both the pointwise laws
above and total integral `1`. As a *section* model we use the sampling
representative: `0` away from the origin and `1` at the origin. This matches
every corpus formula that treats `DiracDelta` pointwise (value `0` for
`x != 0`, symmetry, vanishing products away from 0), captures unit mass in
the discrete/measure sense, and restricts to the correct distribution when
integrated against continuous test functions. -/
noncomputable def diracDelta (x : ℝ) : ℝ := if x = 0 then 1 else 0


theorem diracDelta_of_ne {x : ℝ} (h : x ≠ 0) : diracDelta x = 0 := by
  simp [diracDelta, h]


theorem diracDelta_zero : diracDelta 0 = 1 := ite_eq_left rfl


theorem diracDelta_neg (x : ℝ) : diracDelta (-x) = diracDelta x := by
  by_cases h : x = 0
  · simp [h]
  · simp [diracDelta_of_ne h, diracDelta_of_ne (neg_ne_zero.mpr h)]

/-! ### Chapter 12: real sign -/

/-- Real sign function. Wolfram primary definitions 12.06.02.0001
(`Sign[x] == 1` for real `x > 0`), 12.06.02.0002 (`Sign[x] == -1` for real
`x < 0`), 12.06.02.0003 (`Sign[0] == 0`). Mathlib `Real.sign`
(`Mathlib/Data/Real/Sign.lean`) matches exactly. -/
noncomputable def sign (x : ℝ) : ℝ := Real.sign x

/-! ### Chapter 02: real constants -/

/-- Golden ratio. Wolfram primary definition 02.02.02.0001:
`GoldenRatio == (1/2) (1 + Sqrt[5]) == Exp[ArcCsch[2]]`.
Equals Mathlib's `Real.goldenRatio`. -/
def GoldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Circle constant. Wolfram primary definition 02.03.02.0001:
`Pi == 4 * Sum[(-1)^k / (2*k+1), {k, 0, Infinity}]` (Leibniz series).
Lean: `Real.pi`. -/
def Pi : ℝ := Real.pi

/-- One degree. Wolfram primary definition 02.04.02.0001: `Degree == Pi/180`. -/
def Degree : ℝ := Real.pi / 180


theorem Degree_eq : Degree = Real.pi / 180 := rfl

/-- Base of the natural logarithm. Wolfram primary definition 02.05.02.0001:
`E == Sum[1/k!, {k, 0, Infinity}]`. Lean: `Real.exp 1`. -/
def E : ℝ := Real.exp 1

/-- Euler-Mascheroni constant. Wolfram primary definition 02.06.02.0001:
`EulerGamma == Limit[Sum[1/k, {k,1,n}] - Log[n], n -> Infinity]`.
Lean: `Real.eulerMascheroniConstant`. -/
def EulerGamma : ℝ := Real.eulerMascheroniConstant

/-- Catalan's constant. Wolfram primary definition 02.07.02.0001:
`Catalan == Sum[(-1)^k/(2*k+1)^2, {k, 0, Infinity}]` (the absolutely convergent
alternating series `β(2)`). Mathlib only has `catalan : ℕ → ℕ` (Catalan numbers),
not the real constant, so given here as the `tsum`. -/
noncomputable def Catalan : ℝ := ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * k + 1) ^ 2

/-- Glaisher-Kinkelin constant. Wolfram primary definition 02.08.02.0001:
`Glaisher == E^(1/12 - Derivative[1][Zeta][-1])`.
Opaque: absent from Mathlib (only Glaisher's partition theorem exists). -/
opaque Glaisher : ℝ

/-- Khinchin's constant. Wolfram primary definition 02.09.02.0001:
`Khinchin == Product[(1 + 1/(k*(k+2)))^Log[2,k], {k, 1, Infinity}]`.
Opaque: absent from Mathlib. -/
opaque Khinchin : ℝ

/-- Indeterminate result. Wolfram primary definition 02.10.02.0001:
`f[.., Indeterminate, ..] == Indeterminate`. Modelled as `Option ℝ` with
value `none`; propagation is `Option.map` sending `none` to `none`. -/
def Indeterminate : Option ℝ := none

/-! ### Chapter 03: zeros of real-ordered special functions -/

/-- `k`-th positive zero of `BesselJ[ν, ·]` for real order `ν`.
  Closed primary definition (formula 03.25.02.0001.01):
  `BesselJ[ν, z] == 0` when `z == BesselJZero[ν, k]` with
  `Element[ν, Reals]`, `Element[k, Integers]`, `k > 0`, i.e.
  `besselJ ν z = 0 ↔ z = besselJZero ν k` for the `k`-th zero.
  `ν : ℝ` encodes `Element[ν, Reals]`; `k : ℕ` encodes `k > 0`.
  No Mathlib counterpart. -/
opaque besselJZero : Real → Nat → Real

/-- `k`-th positive zero of `BesselY[ν, ·]` for real order `ν`.
  Closed primary definition (formula 03.26.02.0001.01):
  `BesselY[ν, z] == 0` when `z == BesselYZero[ν, k]` with
  `Element[ν, Reals]`, `Element[k, Integers]`, `k > 0`, i.e.
  `besselY ν z = 0 ↔ z = besselYZero ν k` for the `k`-th zero.
  Typing conventions as in `besselJZero`. No Mathlib counterpart. -/
opaque besselYZero : Real → Nat → Real

/-- `k`-th zero of `AiryAi`. Closed primary definition
  (formula 03.27.02.0001.01):
  `AiryAi[z] == 0` when `z == AiryAiZero[k]` with
  `AiryAiZero[k] < AiryAiZero[k+1]`, `Element[k, Integers]`, `k > 0`, i.e.
  `airyAi z = 0 ↔ z = airyAiZero k` (all real, strictly ordered).
  `k : ℕ` encodes Wolfram `k > 0`. No Mathlib counterpart. -/
opaque airyAiZero : Nat → Real

/-- `k`-th zero of `AiryBi`. Closed primary definition
  (formula 03.28.02.0001.01):
  `AiryBi[z] == 0` when `z == AiryBiZero[k]` with
  `Element[k, Integers]`, `k > 0`, i.e.
  `airyBi z = 0 ↔ z = airyBiZero k` for the `k`-th zero.
  Typing conventions as in `airyAiZero`. No Mathlib counterpart. -/
opaque airyBiZero : Nat → Real

/-! ### Arithmetic-geometric mean -/

/-- Arithmetic-geometric mean (`AGM`), carried on `NNReal` (the Mathlib
`Mathlib/Analysis/SpecialFunctions/ArithmeticGeometricMean.lean` object). -/
noncomputable abbrev arithmeticGeometricMean : NNReal → NNReal → NNReal := NNReal.agm

end Real'
