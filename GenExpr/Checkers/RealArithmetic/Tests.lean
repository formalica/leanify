module

import GenExpr.Checkers.RealArithmetic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import GenExpr.Funcs

set_option linter.privateModule false

noncomputable def ceilSqrt (n : ℕ) : ℕ := ⌈Real.sqrt n⌉₊

/-- info: RealArithmetic verified 2 -/
#guard_msgs in
#real_arithmetic ceilSqrt 2 => 2

/-- info: RealArithmetic verified 2 -/
#guard_msgs in
#real_arithmetic ⌊Real.sqrt 3 + (0.5 : ℝ)⌋ => 2

/-- info: RealArithmetic verified 3 -/
#guard_msgs in
#real_arithmetic ⌊Real.pi⌋ => 3

/-- info: RealArithmetic verified 1 -/
#guard_msgs in
#real_arithmetic 2 * Real.cos (Real.pi / 3) => 1

/-- info: RealArithmetic verified -1 -/
#guard_msgs in
#real_arithmetic 2 * Real.sin (-Real.pi / 6) => -1

/-- info: RealArithmetic verified 4 -/
#guard_msgs in
#real_arithmetic (2 * ∫ x in (0 : ℝ)..2, x) => 4

/-- info: RealArithmetic verified 1 -/
#guard_msgs in
#real_arithmetic (∑' k : ℕ, (k : ℝ) / 2 ^ (k + 1)) => 1

/-- info: RealArithmetic verified 3 -/
#guard_msgs in
#real_arithmetic GenExpr.Funcs.hypergeom [-1, -2] [1] 1 => 3

/-- info: RealArithmetic verified 2 -/
#guard_msgs in
#real_arithmetic Complex.im ((1 + Complex.I)^2) => 2

/-- error: RealArithmetic mismatch, expected 1, got some 2 -/
#guard_msgs in
#real_arithmetic ceilSqrt 2 => 1
