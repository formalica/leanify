/-
`WolframFuncs/Nat.lean` — primary definitions of the Wolfram functions that are defined
neither on the complex numbers nor on the integers, only on the naturals,
hand-written.

These are the combinatorial/arithmetic functions whose carrier is `ℕ`
(`Factorial`, `Binomial`, `Fibonacci`, `PartitionsP`, `EulerPhi`, `Prime`, …).
Everything here lives in `namespace Nat'`; see `WolframFuncs/Complex.lean` (`Complex'`)
and `WolframFuncs/Int.lean` (`Int'`) for the other two domains.

Each docstring cites the Wolfram formula IDs it was translated from.
-/

import Mathlib.Combinatorics.Enumerative.Bell
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.PrimeCounting

noncomputable section

open Complex Nat Finset BigOperators

namespace Nat'

/-! ### Chapters 04 + 13: integer functions and number theory -/

/-- Natural-number remainder (nonnegative-input case of 04.06.02.0001). -/
abbrev natMod (m n : ℕ) : ℕ := m % n

/-- Binary GCD on naturals. Wolfram 04.08.02.0001 is variadic -/
abbrev natGcd (m n : ℕ) : ℕ := Nat.gcd m n

/-- Binary LCM on naturals. Wolfram 04.10.02.0001 is variadic
(least positive common multiple); fold this over a list. Core `Nat.lcm`. -/
abbrev natLcm (m n : ℕ) : ℕ := Nat.lcm m n

/-- Fibonacci numbers. Wolfram 04.11.02.0001 gives Binet's formula
`(GoldenRatio^ν - Cos[νπ]/GoldenRatio^ν) / Sqrt[5]`.
Mathlib `Nat.fib` (`Mathlib/Data/Nat/Fib/Basic.lean`). -/
abbrev fibonacci (n : ℕ) : ℕ := Nat.fib n

/-- Bernoulli numbers (04.13.02.0001, EGF `t/(E^t-1)`).
Mathlib root `bernoulli : ℕ → ℚ` (`Mathlib/NumberTheory/Bernoulli.lean`). -/
abbrev bernoulliB (n : ℕ) : ℚ := bernoulli n

/-- Stirling numbers of the second kind. Primary definitions 04.15.02.0001
  (`StirlingS2[n, m] == (1/m!) Sum[(-1)^(m-k) Binomial[m, k] k^n, {k, 0, m}]`) and
  04.15.02.0002 (`StirlingS2[0, m] == KroneckerDelta[m]`).
  Mathlib `Nat.stirlingSecond`. -/
abbrev stirlingS2 (n m : ℕ) : ℕ := Nat.stirlingSecond n m

/-- Helper: `partitionsPGo n k` is the number of partitions of `n` into positive
parts each `≤ k`, via `p(n,k) = p(n,k-1) + p(n-k,k)` (the `k > n` case is guarded
so the `use k` branch vanishes). -/
def partitionsPGo : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, 0 => 0
  | n + 1, k + 1 =>
      partitionsPGo (n + 1) k +
        if k + 1 ≤ n + 1 then partitionsPGo (n + 1 - (k + 1)) (k + 1) else 0
termination_by n k => (n, k)
decreasing_by all_goals simp_wf; omega

/-- Unrestricted partition numbers. Primary definitions 04.16.02.0001
  (`PartitionsP[n] == SeriesTerm[Product[1/(1 - t^k), {k, 1, Infinity}], {t, 0, n}]`
  for `n >= 0`) and 04.16.02.0002 (`PartitionsP[n] == 0` for `n < 0`).
  `partitionsP n` counts partitions of `n` into positive parts (`p(n, n)`). -/
def partitionsP (n : ℕ) : ℕ := partitionsPGo n n

/-- Helper: `partitionsQGo n k` is the number of partitions of `n` into distinct
positive parts each `≤ k`, via `q(n,k) = q(n,k-1) + q(n-k,k-1)`. -/
def partitionsQGo : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, 0 => 0
  | n + 1, k + 1 =>
      partitionsQGo (n + 1) k +
        if k + 1 ≤ n + 1 then partitionsQGo (n + 1 - (k + 1)) k else 0
termination_by n k => (n, k)
decreasing_by all_goals simp_wf; omega

/-- Partitions into distinct parts. Primary definitions 04.17.02.0001
  (`PartitionsQ[n] == SeriesTerm[Product[1 + t^k, {k, 1, Infinity}], {t, 0, n}]`
  for `n >= 0`) and 04.17.02.0002 (`PartitionsQ[n] == 0` for `n < 0`).
  `partitionsQ n` counts partitions of `n` into distinct parts (`q(n, n)`). -/
def partitionsQ (n : ℕ) : ℕ := partitionsQGo n n

/-- Lucas numbers (04.22.02.0001). `L 0 = 2`, `L (n+1) = fib (n+2) + fib n`. -/
def lucasL : ℕ → ℕ
  | 0 => 2
  | n + 1 => Nat.fib (n + 2) + Nat.fib n

/-- Bell numbers. Primary definition 04.23.02.0001, with EGF
  `BellB[n] == n! SeriesTerm[E^((E^t - 1) z), {t, 0, n}]` (see `bellBPoly`).
  Mathlib `Nat.bell` (`Mathlib/Combinatorics/Enumerative/Bell.lean`) is the
  standard Bell number (partitions of an `n`-element set). -/
abbrev bellNumber : ℕ → ℕ := Nat.bell

/-- Prime factorisation. Primary definitions 13.01.02.0001-0003
  (`FactorInteger[n]` as the exponent multiset `ℕ →₀ ℕ`).
Mathlib `Nat.factorization`. -/
abbrev factorInteger (n : ℕ) : ℕ →₀ ℕ := Nat.factorization n

/-- Ordered divisor finset. Primary definitions 13.02.02.0001-0003
  (`Divisors[n]`; the `d`-divisor form 13.02.02.0002 is the same set).
Mathlib `Nat.divisors : ℕ → Finset ℕ`. -/
abbrev natDivisors (n : ℕ) : Finset ℕ := Nat.divisors n

/-- The `n`-th prime, 1-indexed. Primary definitions 13.03.02.0001-0002
  (`Prime[1] == 2`).
Mathlib `Nat.nth` is 0-indexed, hence the `n - 1` shift. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Sum of `k`-th powers of divisors. Primary definitions 13.05.02.0001-0002
  (`DivisorSigma[k, n]`). Mathlib `ArithmeticFunction.sigma`. -/
def divisorSigma (k n : ℕ) : ℕ := ArithmeticFunction.sigma k n

/-- Euler totient. Primary definitions 13.06.02.0001-0002
  (`EulerPhi[n]`, counting residues coprime to `n`). Mathlib `Nat.totient`. -/
abbrev eulerPhi (n : ℕ) : ℕ := Nat.totient n

/-- Carmichael function (13.09.02.0001). Mathlib `ArithmeticFunction.carmichael`. -/
noncomputable def carmichaelLambda (n : ℕ) : ℕ := ArithmeticFunction.carmichael n

/-- Digit multiplicities. Primary definitions 13.10.02.0001
  (`DigitCount[n, 2, 1] == n - Sum[Floor[n/2^k], {k, 1, Infinity}]`) and
  13.10.02.0002 (the general `DigitCount[n, b]`). Here `digitCount n b d` is
  the number of occurrences of digit `d` in the base-`b` expansion of `n`
  (Mathlib `Nat.digits b n`, counted with `List.count`). -/
def digitCount (n b d : ℕ) : ℕ := (Nat.digits b n).count d

/-- Sum-of-`k`-squares counts (13.12.02.0001): the number `r_k(n)` of
representations of `n` as a sum of `k` integer squares, counting order and signs.
Since `Σ xᵢ² = n` forces `|xᵢ| ≤ √n`, the sum is over the finite box
`[-⌊√n⌋, ⌊√n⌋]^k`. -/
def squaresR (k n : ℕ) : ℕ :=
  let m := Nat.sqrt n
  ((Finset.univ : Finset (Fin k → Fin (2 * m + 1))).filter fun t =>
    (∑ i : Fin k, (((t i).val : ℤ) - m) ^ 2) = (n : ℤ)).card

/-- Factorial on naturals, Mathlib `Nat.factorial`.
Wolfram primary 06.01.02.0001.01: `n! == Gamma[n + 1]`; the negative-argument
case 06.01.02.0002.01 gives `ComplexInfinity`;
Mathlib: `Real.Gamma_nat_eq_factorial`, `Complex.Gamma_nat_eq_factorial`. -/
abbrev wolframFactorial : ℕ → ℕ := Nat.factorial

/-- Double factorial on naturals, Mathlib `Nat.doubleFactorial`.
Wolfram primary 06.02.02.0001.01:
`n!! == (2/Pi)^((1/4) (1 - Cos[Pi n])) 2^(n/2) Gamma[n/2 + 1]`. -/
abbrev wolframDoubleFactorial : ℕ → ℕ := Nat.doubleFactorial

/-- Binomial coefficient on naturals, Mathlib `Nat.choose`.
Wolfram primaries 06.03.02.0001.01 (generic case via Gamma) and
06.03.02.0002.01 (vanishing case `Binomial[n,k] == 0` for `k ≤ n < 0`);
generic complex extension is `Complex'.binomial` (see `WolframFuncs.lean`). -/
abbrev wolframChoose : ℕ → ℕ → ℕ := Nat.choose

/-- Multinomial coefficient (Finset form), Mathlib `Nat.multinomial`.
Wolfram primaries 06.04.02.0001.01 (generic case via Gamma ratio) and
06.04.02.0002.01 (vanishing case `Multinomial[...] == 0` for negative total). -/
abbrev wolframMultinomial (s : Finset α) (f : α → ℕ) : ℕ := Nat.multinomial s f

/-- Catalan numbers on naturals, Mathlib `catalan` (root namespace,
`Mathlib/Combinatorics/Enumerative/Catalan/Basic.lean`).
Wolfram primary 06.41.02.0001.01 (complex form):
`CatalanNumber[z] == (2^(2z) Gamma[z + 1/2])/(Sqrt[Pi] Gamma[z + 2])`;
Mathlib: `catalan_eq_centralBinom_div`. -/
abbrev wolframCatalanNumber : ℕ → ℕ := catalan

end Nat'
