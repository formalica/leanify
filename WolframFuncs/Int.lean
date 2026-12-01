/-
`WolframFuncs/Int.lean` — primary definitions of the Wolfram functions that are *not*
defined on the complex numbers but are defined on the integers, hand-written.

These are the rounding/divisibility/number-theoretic functions whose natural
carrier is `ℤ` (plus the real constants and real-line functions such as
`Pi`, `E`, `Floor`, `UnitStep`, which are non-complex scalars). Everything here
lives in `namespace Int'`; see `WolframFuncs/Complex.lean` (`Complex'`) and
`WolframFuncs/Nat.lean` (`Nat'`) for the other two domains.

Each docstring cites the Wolfram formula IDs it was translated from.
-/

import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Round
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.NumberTheory.PrimeCounting

noncomputable section

open Complex Nat Finset BigOperators

namespace Int'

/-! ### Chapter 01: elementary functions (primary definitions 01.*) -/

/-- Binary maximum on the reals. Primary definition 01.34.02.0001:
  `Max[x1, x2] == (1/2)(x1 + x2 + Sqrt[(x1 - x2)^2])`; the variadic case
  01.34.02.0002 folds it left-associatively. Lean: `max`. -/
abbrev maxReal (x y : ℝ) : ℝ := max x y

/-- Binary minimum on the reals. Primary definition 01.35.02.0001:
  `Min[x1, x2] == (1/2)(x1 + x2 - Sqrt[(x1 - x2)^2])`; the variadic case
  01.35.02.0002 folds it left-associatively. Lean: `min`. -/
abbrev minReal (x y : ℝ) : ℝ := min x y

/-! ### Chapters 04 + 13: integer functions and number theory -/

/-- Floor of a real number: greatest integer `n` with `n ≤ x`.
Wolfram primary definition 04.01.02.0001: `Floor[x] == n` with `n ≤ x < n+1`.
Mathlib `Int.floor` (`Mathlib/Algebra/Order/Floor/Defs.lean`). -/
noncomputable abbrev realFloor (x : ℝ) : ℤ := Int.floor x

/-- Ceiling of a real number: least integer `n` with `x ≤ n`.
Wolfram primary definition 04.02.02.0001: `Ceiling[x] == n` with
`n-1 < x ≤ n`. Mathlib `Int.ceil`. -/
noncomputable abbrev realCeil (x : ℝ) : ℤ := Int.ceil x

/-- Nearest integer to a real number.
Wolfram primary definition 04.03.02.0001: `Round[x] == n` with `|x - n| < 1/2`; exact halves
round to the even neighbour (04.03.02.0003, 04.03.02.0004), unlike Mathlib's `round`, which
rounds them up. -/
noncomputable def nearestInt (x : ℝ) : ℤ :=
  if Int.fract x = 1 / 2 then 2 * round (x / 2) else round x

/-- Truncation toward zero.
Wolfram primary definition 04.04.02.0001: `IntegerPart[x] == n` with
`0 ≤ Sign[x] * (x - n) < 1`, i.e. `n` is `x` rounded toward zero. -/
noncomputable def integerPart (x : ℝ) : ℤ :=
  if 0 ≤ x then Int.floor x else Int.ceil x

/-- Signed fractional part `x - IntegerPart[x]`, keeping the sign of `x`.
Wolfram primary definition 04.05.02.0001. Note this differs from `Int.fract`
(`Mathlib/Algebra/Order/Floor/Defs.lean`, `x - Int.floor x`), which is always
nonnegative on `ℝ`. -/
noncomputable def fractionalPart (x : ℝ) : ℝ := x - (integerPart x : ℝ)

/-- Integer remainder: `Mod[m, n] == m - n * Floor[m/n]`
(04.06.02.0001). Lean core `Int` `%` is floor-mod, matching `Floor[m/n]`. -/
abbrev intMod (m n : ℤ) : ℤ := m % n

/-- Truncated quotient: `Quotient[m, n] == Floor[m/n]` (04.07.02.0001).
Lean core `Int` division is floor division, hence matches. -/
abbrev intQuotient (m n : ℤ) : ℤ := m / n

/-- Binary GCD with (possibly negative) integer inputs; cf. the
Gaussian-integer maximality formulation 04.08.02.0002. Lean core `Int.gcd`. -/
abbrev intGcd (m n : ℤ) : ℕ := Int.gcd m n

/-- Pairwise extended GCD. Wolfram 04.09.02.0001 is variadic, returning the gcd
plus a coefficient vector with `g == Σ nᵢ rᵢ`. This returns `(g, r, s)` with
`g = Int.gcd m n` (as a `ℕ`) and `(g : ℤ) = m * r + s * n` coefficients from
Mathlib `Int.gcdA`/`Int.gcdB` (`Mathlib/Data/Int/GCD.lean`). -/
def extendedGCD (m n : ℤ) : ℕ × ℤ × ℤ := (Int.gcd m n, Int.gcdA m n, Int.gcdB m n)

/-- LCM with (possibly negative) integer inputs via `natAbs`;
cf. the Gaussian norm-minimality formulation 04.10.02.0002. -/
def intLcm (m n : ℤ) : ℕ := Nat.lcm m.natAbs n.natAbs

/-- Euler (secant/tangent, "up/down") numbers (04.12.02.0001, EGF
`E^(t/2)/(E^t+1)`). No Mathlib counterpart found, so opaque. -/
opaque eulerE : ℕ → ℤ

/-- Signed Stirling numbers of the first kind (04.14.02.0001). -/
def stirlingS1 (n m : ℕ) : ℤ := (-1 : ℤ) ^ (n - m) * (Nat.stirlingFirst n m : ℤ)

/-- Discrete delta at one point: `1` iff `n == 0`. Primary definitions
  04.18.02.0001 (`DiscreteDelta[n] == 1` when `n == 0`), 04.18.02.0002
  (`== 0` when `n != 0`) and 04.18.02.0003 (the `Piecewise` form). -/
def discreteDelta (n : ℤ) : ℤ := if n = 0 then 1 else 0

/-- Multivariate discrete delta. Primary definitions 04.19.02.0001 (`== 1` when
  every component vanishes) and 04.19.02.0002 (`== 0` otherwise). -/
def discreteDeltaList (ns : List ℤ) : ℤ := if ∀ n ∈ ns, n = 0 then 1 else 0

/-- Single-argument Kronecker delta. Primary definitions 04.24.02.0001
  (`KroneckerDelta[n] == 1` at `0`), 04.24.02.0002 (`== 0` elsewhere) and
  04.24.02.0003 (the `Piecewise` form). -/
abbrev kroneckerDelta (n : ℤ) : ℤ := discreteDelta n

/-- Binary Kronecker delta: `1` iff `m = n`. -/
def kroneckerDeltaEq (m n : ℤ) : ℤ := if m = n then 1 else 0

/-- Multivariate Kronecker delta. Primary definitions 04.20.02.0001 (`== 1` when
  all entries agree) and 04.20.02.0002 (`== 0` otherwise). -/
def kroneckerDeltaList (ns : List ℤ) : ℤ :=
  if ∀ m ∈ ns, ∀ n ∈ ns, m = n then 1 else 0

/-- Number of inversions of a list: pairs `(i < j)` with `ns[i] > ns[j]`.
Helper for `signature`/`leviCivita`. -/
def inversions : List ℤ → ℕ
  | [] => 0
  | x :: xs => (xs.filter (fun y => x > y)).length + inversions xs

/-- Signature (sign of the underlying permutation) of a list of integers:
`(-1)^(inversions)` when all entries are distinct, `0` when any two coincide.
Wolfram primary definitions 04.21.02.0001 (`Signature[{n₁,…,n_d}] == (-1)^t`)
and 04.21.02.0002 (`== 0` when two entries coincide). -/
def signature (ns : List ℤ) : ℤ :=
  if ns.Nodup then (-1 : ℤ) ^ (inversions ns) else 0

/-- Levi-Civita symbol (04.21.02.0001/0002); equal to `signature` on a list
of indices. -/
abbrev leviCivita (ns : List ℤ) : ℤ := signature ns

/-- Prime counting function. Primary definitions 13.04.02.0001-0002
  (`PrimePi[x]`, counting primes `<= x`).
Mathlib `Nat.primeCounting`. -/
noncomputable def primePi (x : ℝ) : ℕ := Nat.primeCounting (Nat.floor x)

/-- Möbius function. Primary definitions 13.07.02.0001-0006 (the product
  characterisation over `Divisors[n]`, plus the `n = 1` and `n = 0` cases).
Mathlib `ArithmeticFunction.moebius`, applied at `n`. -/
def moebiusMu (n : ℕ) : ℤ := ArithmeticFunction.moebius n

/-- Jacobi symbol (13.08.02.0001). Mathlib `jacobiSym`. -/
abbrev jacobiSymbol (a : ℤ) (b : ℕ) : ℤ := jacobiSym a b

/-- Kronecker symbol (13.11.02.0001): the extension of the Jacobi symbol to all
integer second arguments, factoring `n = sgn·2^v·m` with `m` odd and setting
`(a/n) = (a/sgn)·(a/2)^v·jacobiSym a m`. Mathlib only provides `jacobiSym` for
odd positive `b`, so the sign and dyadic parts are handled here. -/
def kroneckerSymbol (a n : ℤ) : ℤ :=
  if n = 0 then (if a = 1 ∨ a = -1 then 1 else 0)
  else
    let sgn : ℤ := if n < 0 then (if a < 0 then -1 else 1) else 1
    let m := n.natAbs
    let v2 := m.factorization 2
    let odd := m / 2 ^ v2
    let twos : ℤ := if a % 2 = 0 then 0 else if a % 8 = 1 ∨ a % 8 = 7 then 1 else -1
    sgn * twos ^ v2 * jacobiSym a odd

/-- Ramanujan tau function. Primary definition 13.13.02.0001:
  `RamanujanTau[n] == (1/2) Integrate[DedekindEta[z]^24/E^(2 Pi I n z),
  {z, -1 + I \[Gamma], 1 + I \[Gamma]}]` for `n >= 0`. It is the coefficient of the
  weight-12 cusp form `DedekindEta^24`, hence integer-valued; the complex L-function
  built from it is `ramanujanTauL` in `WolframFuncs/Complex.lean`.
  No Mathlib counterpart, so opaque. -/
opaque ramanujanTau : ℕ → ℤ

