/-
`WolframFuncs/Complex.lean` — primary definitions of the Wolfram functions whose
domain is (or extends to) the complex numbers, hand-written.

Source: the 526 `Primary definition` pages in `html/`; each docstring cites the
Wolfram formula IDs it was translated from. Companion files: `WolframFuncs/Int.lean`
(namespace `Int'`) for the functions that only make sense on `ℤ`, and
`WolframFuncs/Nat.lean` (namespace `Nat'`) for those only on `ℕ`.

All declarations live in `namespace Complex'`, the same namespace `WolframFuncs.lean`
uses for its opaque kernels, so `Complex'.sin`, `Complex'.erf`, … resolve
uniformly. Names that `WolframFuncs.lean` already defines are *not* redeclared here.
-/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Int.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pochhammer
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import WolframFuncs.Int

noncomputable section

open Complex Nat Finset BigOperators

namespace Complex'

/-! ### Chapter 01: elementary functions (primary definitions 01.*) -/

/-- Square root. Primary definitions 01.01.02.0001 (`Sqrt[z] == z^(1/2)`) and
  01.01.02.0002 (binomial series `Sqrt[z] == Sum[(Pochhammer[-(1/2),k] (1-z)^k)/k!]`
  for `Abs[z-1] < 1`). Lean: `Complex.sqrt`. -/
abbrev sqrt (z : ℂ) : ℂ := Complex.sqrt z

/-- Power function. Primary definitions 01.02.02.0001 (`z^0 == 1` for `z ≠ 0`),
  01.02.02.0002 (`z^k == z·…·z` for integer `k > 0`) and
  01.02.02.0003 (`z^a == Sum[(Log[z]^k a^k)/k!, {k, 0, Infinity}]`).
  Lean: `Complex.cpow`, whose logarithm branch matches Wolfram's principal one. -/
noncomputable abbrev cpow (z a : ℂ) : ℂ := z ^ a

/-- Exponential function. Primary definition 01.03.02.0001: `Exp[z] == E^z`.
  Lean: `Complex.exp`. -/
abbrev exp (z : ℂ) : ℂ := Complex.exp z

/-- Natural logarithm. Primary definition 01.04.02.0001 (Mercator series
  `Log[z] == Sum[((-1)^(k-1) (z-1)^k)/k, {k, 1, Infinity}]` for `Abs[z-1] < 1`).
  Lean: `Complex.log`, the principal branch. -/
noncomputable abbrev log (z : ℂ) : ℂ := Complex.log z

/-- Two-argument logarithm. Primary definition 01.05.02.0001:
  `Log[a, z] == Log[z]/Log[a]`. -/
noncomputable def logBase (a z : ℂ) : ℂ := Complex.log z / Complex.log a

/-- Sine. Primary definition 01.06.02.0001:
  `Sin[z] == (E^(I z) - E^((-I) z))/(2 I)`. Lean: `Complex.sin`. -/
abbrev sin (z : ℂ) : ℂ := Complex.sin z

/-- Cosine. Primary definition 01.07.02.0001:
  `Cos[z] == (E^(I z) + E^((-I) z))/2`. Lean: `Complex.cos`. -/
abbrev cos (z : ℂ) : ℂ := Complex.cos z

/-- Tangent. Primary definition 01.08.02.0001: `Tan[z] == Sin[z]/Cos[z]`.
  Lean: `Complex.tan`. -/
abbrev tan (z : ℂ) : ℂ := Complex.tan z

/-- Hyperbolic sine. Primary definition 01.19.02.0001:
  `Sinh[z] == (E^z - E^(-z))/2`. Lean: `Complex.sinh`. -/
abbrev sinh (z : ℂ) : ℂ := Complex.sinh z

/-- Hyperbolic cosine. Primary definition 01.20.02.0001:
  `Cosh[z] == (E^z + E^(-z))/2`. Lean: `Complex.cosh`. -/
abbrev cosh (z : ℂ) : ℂ := Complex.cosh z

/-- Hyperbolic tangent. Primary definition 01.21.02.0001: `Tanh[z] == Sinh[z]/Cosh[z]`.
  Lean: `Complex.tanh`. -/
abbrev tanh (z : ℂ) : ℂ := Complex.tanh z

/-- Two-argument inverse tangent. Primary definition 01.15.02.0001:
  `ArcTan[x, y] == (-I) Log[(x + I y)/Sqrt[x^2 + y^2]]`. No `atan2` in
  Mathlib, so it is stated from that logarithm formula. -/
noncomputable def arctanTwo (x y : ℂ) : ℂ :=
  -Complex.I * Complex.log ((x + Complex.I * y) / Complex.sqrt (x ^ 2 + y ^ 2))

/-- Lambert W function. Primary definition 01.31.02.0001: `ProductLog[z] == ProductLog[0, z]`,
  i.e. the principal branch, the solution of `w E^w = z` (01.32.02.0001).
  No `productLog` in Mathlib, so opaque. -/
opaque productLog : ℂ → ℂ

/-- Generalized Lambert W function, `k`-th branch. Primary definition
  01.32.02.0001: `z == w E^w` with `w == ProductLog[k, z]`, `k ∈ ℤ`.
  No Mathlib counterpart, so opaque. -/
opaque productLogBranch : ℤ → ℂ → ℂ

/-- `k`-th root of a polynomial. Primary definition 01.33.02.0001:
  `Sum[Subscript[a, j] z^j, {j, 0, n}] == 0` with
  `z == Root[Function[z, Sum[Subscript[a, j] z^j, {j, 0, n}]], k]`.
  Modelled as the `k`-th root of a polynomial `p`, `1 ≤ k ≤ p.natDegree`.
  Mathlib has no root-*finding* object for general polynomials, so opaque. -/
opaque polyRoot : Polynomial ℂ → ℕ → ℂ

/-- Sinc function. Primary definitions 01.36.02.0001 (`Sinc[z] == Sin[z]/z` for
  `z ≠ 0`), 01.36.02.0002 (`Sinc[0] == 1`) and 01.36.02.0003 (the `Piecewise` form).
  Mathlib only defines the real `sinc`, so the complex version is given here. -/
noncomputable def sinc (z : ℂ) : ℂ := if z = 0 then 1 else Complex.sin z / z

/-- Evaluation of a polynomial, i.e. `Sum[Subscript[a, j] z^j, {j, 0, n}]`
  as it appears in the `Root` primary definition 01.33.02.0001. -/
def polyEval (p : Polynomial ℂ) (z : ℂ) : ℂ := p.eval z

/-! ### Inverse and reciprocal trigonometric and hyperbolic functions

These live in `Complex'` alongside the elementary functions; they were
previously in `WolframFuncs.lean`, which now serves only as the barrel file.
-/

/-- Inverse sine. Primary definition 01.12.02.0001. Mathlib has no complex
`arcsin`; defined constructively from the principal log form
`arcsin z = -I Log[I·z + √(1 - z²)]`. The argument never vanishes (it would
force `-z² = 1 - z²`), so this is defined on all of `ℂ`; in particular
`arcsin 1 = π/2` and `arcsin (-1) = -π/2`, matching the principal branch. -/
noncomputable def arcsin : ℂ → ℂ := fun z =>
  -Complex.I * Complex.log (Complex.I * z + Complex.sqrt (1 - z ^ 2))

/-- Inverse cosine. Primary definition 01.13.02.0001. The principal branch,
constructive log form: `arccos z = π/2 - arcsin z` (the same branch difference
Wolfram uses). -/
noncomputable def arccos : ℂ → ℂ := fun z =>
  ((Real.pi : ℝ) : ℂ) / 2 - arcsin z

/-- Inverse tangent. Primary definition 01.14.02.0001: principal branch of the
inverse of `Tan`. Lean: `Complex.arctan` from
`Mathlib.Analysis.SpecialFunctions.Complex.Arctan`. -/
def arctan : ℂ → ℂ := Complex.arctan

/-- Inverse cotangent. Primary definitions 01.16.02.0001-0002. Mathlib has no
complex `arccot`; constructive: `arccot z = arctan (1/z)`. -/
noncomputable def arccot : ℂ → ℂ := fun z => arctan (1 / z)

/-- Inverse secant. Primary definition 01.18.02.0001. Mathlib has no complex
`arcsec`; constructive: `arcsec z = arccos (1/z)` with the piecewise
principal branch of `arccos`. -/
noncomputable def arcsec : ℂ → ℂ := fun z => arccos (1 / z)

/-- Inverse cosecant. Primary definition 01.17.02.0001. Mathlib has no complex
`arccsc`; constructive: `arccsc z = arcsin (1/z)`. -/
noncomputable def arccsc : ℂ → ℂ := fun z => arcsin (1 / z)

/-- Alias for `arcsin` matching the Wolfram head `ArcSin`. -/
def arcSin := arcsin
/-- Alias for `arccos` matching the Wolfram head `ArcCos`. -/
def arcCos := arccos
/-- Alias for `arctan` matching the Wolfram head `ArcTan`. -/
def arcTan := arctan
/-- Alias for `arccot` matching the Wolfram head `ArcCot`. -/
def arcCot := arccot
/-- Alias for `arcsec` matching the Wolfram head `ArcSec`. -/
def arcSec := arcsec
/-- Alias for `arccsc` matching the Wolfram head `ArcCsc`. -/
def arcCsc := arccsc

/-- Inverse hyperbolic sine. Primary definition 01.25.02.0001. Mathlib has no
complex `arcsinh`; constructive log form
`arcsinh z = Log[z + √(1 + z²)]`, the algebraic inverse of `sinh` (the log
argument never vanishes since `z + √(1+z²) = 0` would force `z² = -1 - z²`). -/
noncomputable def arcsinh : ℂ → ℂ := fun z =>
  Complex.log (z + Complex.sqrt (1 + z ^ 2))

/-- Inverse hyperbolic cosine. Primary definition 01.26.02.0001. Mathlib has
no complex `arccosh`; constructive log form `arccosh z = Log[z + √(z² - 1)]`
(principal branch difference `+π·I` at the inner-branch cut is absorbed by
`Complex.log`). -/
noncomputable def arccosh : ℂ → ℂ := fun z =>
  Complex.log (z + Complex.sqrt (z ^ 2 - 1))

/-- Inverse hyperbolic tangent. Primary definition 01.27.02.0001. Constructive
log form `arctanh z = (Log[1 + z] - Log[1 - z])/2`. -/
noncomputable def arctanh : ℂ → ℂ := fun z =>
  (Complex.log (1 + z) - Complex.log (1 - z)) / 2

/-- Inverse hyperbolic cotangent. Primary definitions 01.28.02.0001-0002.
Constructive: `arccoth z = arctanh (1/z)` for `z ≠ 0` (principal branch,
matching Wolfram's `ArcCoth`). -/
noncomputable def arccoth : ℂ → ℂ := fun z => arctanh (1 / z)

/-- Inverse hyperbolic secant. Primary definition 01.30.02.0001. Mathlib has
no complex `arcsech`; constructive: `arcsech z = arccosh (1/z)`. -/
noncomputable def arcsech : ℂ → ℂ := fun z => arccosh (1 / z)

/-- Inverse hyperbolic cosecant. Primary definition 01.29.02.0001. Mathlib has
no complex `arccsch`; constructive: `arccsch z = arcsinh (1/z)`. -/
noncomputable def arccsch : ℂ → ℂ := fun z => arcsinh (1 / z)

/-- Alias for `arcsinh` matching the Wolfram head `ArcSinh`. -/
def arcSinh := arcsinh
/-- Alias for `arccosh` matching the Wolfram head `ArcCosh`. -/
def arcCosh := arccosh
/-- Alias for `arctanh` matching the Wolfram head `ArcTanh`. -/
def arcTanh := arctanh
/-- Alias for `arccoth` matching the Wolfram head `ArcCoth`. -/
def arcCoth := arccoth
/-- Alias for `arcsech` matching the Wolfram head `ArcSech`. -/
def arcSech := arcsech
/-- Alias for `arccsch` matching the Wolfram head `ArcCsch`. -/
def arcCsch := arccsch

/-- Cotangent. Primary definition 01.09.02.0001: `Cot[z] == Cos[z]/Sin[z]`. -/
def cot (z : ℂ) : ℂ := Complex.cos z / Complex.sin z

/-- Secant. Primary definition 01.11.02.0001: `Sec[z] == 1/Cos[z]`. -/
def sec (z : ℂ) : ℂ := 1 / Complex.cos z

/-- Cosecant. Primary definition 01.10.02.0001: `Csc[z] == 1/Sin[z]`. -/
def csc (z : ℂ) : ℂ := 1 / Complex.sin z

/-- Hyperbolic cotangent. Primary definition 01.22.02.0001:
`Coth[z] == Cosh[z]/Sinh[z]`. -/
def coth (z : ℂ) : ℂ := Complex.cosh z / Complex.sinh z

/-- Hyperbolic secant. Primary definition 01.24.02.0001: `Sech[z] == 1/Cosh[z]`. -/
def sech (z : ℂ) : ℂ := 1 / Complex.cosh z

/-- Hyperbolic cosecant. Primary definition 01.23.02.0001: `Csch[z] == 1/Sinh[z]`. -/
def csch (z : ℂ) : ℂ := 1 / Complex.sinh z

/-- Alias for `cot` matching the Wolfram head `Cot`. -/
def Cot := cot
/-- Alias for `sec` matching the Wolfram head `Sec`. -/
def Sec := sec
/-- Alias for `csc` matching the Wolfram head `Csc`. -/
def Csc := csc
/-- Alias for `coth` matching the Wolfram head `Coth`. -/
def Coth := coth
/-- Alias for `sech` matching the Wolfram head `Sech`. -/
def Sech := sech
/-- Alias for `csch` matching the Wolfram head `Csch`. -/
def Csch := csch

/-! ### Error functions, incomplete gamma, Fresnel integrals, and the
generalized hypergeometric kernel

Previously in `WolframFuncs.lean`, which now serves only as the barrel file.
-/

/-- Generalized hypergeometric function `pFq` (Multiset parameters).
`Complex'.HGFun a b z == (b.map Complex.Gamma).prod * Complex.regularizedHGFun a b z`,
i.e. *non-regularized* `pFq` from Mathlib's regularized kernel. -/
def HGFun (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  (b.map Complex.Gamma).prod * Complex.regularizedHGFun a b z

/-- Error function, defined by its primary-definition series
`(2/√π)·Σ{(-1)^k·z^(2k+1) / (k!·(2k+1))}` (06.25.02.0001.01). -/
def erf (z : ℂ) : ℂ :=
  (2 / (Real.sqrt Real.pi : ℂ)) *
    (∑' k : ℕ, ((-1 : ℂ) ^ k * z ^ (2 * (k : ℂ) + 1)) /
      (((k.factorial : ℂ)) * ((2 * (k : ℂ)) + 1)))

/-- Complementary error function, `Erfc[z] == 1 - Erf[z]` (06.27.02.0001.01). -/
def erfc (z : ℂ) : ℂ := 1 - erf z

/-- Imaginary-part error function, `Erfi[z] == -I·Erf[I·z]` (06.28.02.0001.01). -/
def erfi (z : ℂ) : ℂ := -Complex.I * erf (Complex.I * z)

/-- Upper incomplete gamma `Γ(a, z)`, defined by the closed series
`Γ(a) - z^a·Σ{(-z)^k / (k!·(a+k))}` over `k ≥ 0`; valid for `a ∉ ℤ_{≤0}` and
agrees with the Wolfram primary definition `Integrate[t^(a-1)/E^t, {t, z, ∞}]`
(06.06.02.0001.01) on that domain. -/
def incompleteGamma (a z : ℂ) : ℂ :=
  Complex.Gamma a - z ^ a *
    (∑' k : ℕ, ((-z) ^ k) / (((k.factorial : ℂ)) * (a + (k : ℂ))))

/-- Fresnel sine integral, `FresnelS[z] == ∫ Sin[(π t²)/2] dt` evaluated at `z`
(06.32.02.0001.01); series form: `Σ z^(4k+3)/((2k+1)!(2·(2k+1)+1))` up to the
`√(π/2)`-normalised Wolfram convention. -/
def fresnelS (z : ℂ) : ℂ :=
  (∑' k : ℕ, ((-1 : ℂ) ^ k * z ^ (4 * (k : ℂ) + 3)) /
    (((2 * k + 1).factorial : ℂ) * ((4 * (k : ℂ)) + 3)))

/-- Fresnel cosine integral, `FresnelC[z] == ∫ Cos[(π t²)/2] dt` evaluated at `z`
(06.33.02.0001.01); series form: `Σ (-1)^k z^(4k+1)/((2k)!(2·(2k)+1))`. -/
def fresnelC (z : ℂ) : ℂ :=
  (∑' k : ℕ, ((-1 : ℂ) ^ k * z ^ (4 * (k : ℂ) + 1)) /
    (((2 * k).factorial : ℂ) * ((4 * (k : ℂ)) + 1)))

/-- Complex binomial coefficient, the generic complex extension of
`Nat.choose` (06.01.02.0001). Opaque: no Mathlib object. -/
opaque binomial : ℂ → ℂ → ℂ

/-! ### Chapter 05: orthogonal polynomials (primary definitions 05.*) -/

/-- Hermite polynomials. Primary definition 05.01.02.0001:
  `HermiteH[n, z] == n! Sum[((-1)^k (2 z)^(n - 2k))/(k! (n - 2k)!), {k, 0, Floor[n/2]}]`
  for `n ≥ 0` (the *physicists'* Hermite polynomials).
  Mathlib only has the *probabilists'* `Polynomial.hermite` (different
  normalisation: `hermite (n+1) = (x - d/dx) hermite n`), so no `abbrev` is
  made; opaque, with `n : ℕ` encoding `n ≥ 0`. -/
opaque hermiteHPoly : ℕ → ℂ → ℂ

/-- Laguerre polynomials. Primary definition 05.02.02.0001:
  `LaguerreL[n, z] == Sum[(Pochhammer[-n, k] z^k)/k!^2, {k, 0, n}]` for `n ≥ 0`.
  No Laguerre object in Mathlib, so opaque. -/
opaque laguerreLPoly : ℕ → ℂ → ℂ

/-- Legendre polynomials. Primary definitions 05.03.02.0001
  (`LegendreP[n, z] == (1/2^n) Sum[(-1)^k Binomial[n, k] Binomial[2n-2k, n] z^(n-2k), {k, 0, Floor[n/2]}]`
  for `n ≥ 0`) and 05.03.02.0002 (`LegendreP[n, z] == LegendreP[-n-1, z]` for `n < 0`).
  No Legendre polynomial object in Mathlib (only Legendre *symbols*), so opaque. -/
opaque legendrePPoly : ℕ → ℂ → ℂ

/-- Chebyshev polynomials of the first kind. Primary definitions 05.04.02.0001
  (`ChebyshevT[n, z] == KroneckerDelta[n,0]/2 + (n/2) Sum[...] + 2^(n-1) z^n` for `n ≥ 0`)
  and 05.04.02.0002 (`ChebyshevT[n, z] == ChebyshevT[-n, z]` for `n < 0`).
  No Chebyshev object in Mathlib, so opaque. -/
opaque chebyshevTPoly : ℕ → ℂ → ℂ

/-- Chebyshev polynomials of the second kind. Primary definitions 05.05.02.0001
  (`ChebyshevU[n, z] == Sum[((-1)^k (n-k)! (2 z)^(n-2k))/(k! (n-2k)!), {k, 0, Floor[n/2]}]`
  for `n ≥ 0`) and 05.05.02.0002 (`ChebyshevU[n, z] == -ChebyshevU[-2-n, z]` for `n < 0`).
  No Chebyshev object in Mathlib, so opaque. -/
opaque chebyshevUPoly : ℕ → ℂ → ℂ

/-- Jacobi polynomials. Primary definition 05.06.02.0001:
  `JacobiP[n, a, b, z] == (1/n!) Sum[(1/k!) Pochhammer[-n, k]
  Pochhammer[a+b+n+1, k] Pochhammer[a+k+1, n-k] ((1-z)/2)^k, {k, 0, n}]` for `n ≥ 0`.
  No Mathlib counterpart, so opaque. -/
opaque jacobiPPoly : ℕ → ℂ → ℂ → ℂ → ℂ

/-- Jacobi polynomial (from hypergeometric representation 07.15.02.0001 with
  integer degree `n`). This is the `n : ℕ` specialization of `jacobiPFun`. -/
noncomputable def jacobiPPolyNat (n : ℕ) (a b z : ℂ) : ℂ :=
  (Complex.Gamma (a + (n : ℂ) + 1) / Complex.Gamma ((n : ℂ) + 1)) *
    Complex.regularizedGaussHGFun (-((n : ℂ))) (a + b + (n : ℂ) + 1) (a + 1)
      ((1 - z) / 2)

/-- Associated Legendre polynomials (Ferrers' type 2 form). Primary definition
  05.07.02.0001: `LegendreP[n, μ, 2, z] == ((1+z)^(μ/2)/(1-z)^(μ/2)) Sum[((Pochhammer[-n, k]
  Pochhammer[n+1, k])/(Gamma[1-μ+k] k!)) ((1-z)/2)^k, {k, 0, n}]` for `n ≥ 0`).
  A fast closed form via the regularized Gauss kernel (07.08.02.0001):
  `((1+z)^(μ/2) / (1-z)^(μ/2))·Hypergeometric2F1Regularized[-n, n+1, 1-μ, (1-z)/2]`. -/
noncomputable def assocLegendreP (n : ℕ) (μ z : ℂ) : ℂ :=
  ((1 + z) ^ (μ / 2) / (1 - z) ^ (μ / 2)) *
    Complex.regularizedGaussHGFun (-(n : ℂ)) ((n : ℂ) + 1) (1 - μ) ((1 - z) / 2)

/-- Generalized (associated) Laguerre polynomials.
  Mathlib lacks Laguerre polynomials; defined via the regularized-confluent form
  (primary definition 07.03.02.0001 with integer degree `n`). -/
noncomputable def genLaguerreLPoly (n : ℕ) (mu z : ℂ) : ℂ :=
  (Complex.Gamma (mu + n + 1) / Complex.Gamma (n + 1)) *
    Complex.regularizedHGFun {(n : ℂ)} {mu + 1} z

/-- Gegenbauer (ultraspherical) polynomials. Primary definition 05.09.02.0001:
  `GegenbauerC[n, λ, z] == Σ{((-1)^k Pochhammer[λ, n-k] (2 z)^(n-2k))/(k! (n-2k)!)}`
  over `k ≤ Floor[n/2]`. Defined directly as a finite sum (no Gegenbauer object
in Mathlib). -/
noncomputable def gegenbauerCPoly (n : ℕ) (mu z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    ((-1 : ℂ) ^ k * (Complex.Gamma (mu + (n - k : ℂ)) / Complex.Gamma (mu)) *
      (2 * z) ^ (n - 2 * k)) /
      (((k.factorial : ℂ)) * ((n - 2 * k).factorial : ℂ))

/-- Spherical harmonics. Primary definitions 05.10.02.0001
  (`SphericalHarmonicY[n, m, θ, φ] == Sqrt[((2n+1)(n-m)!)/(4 Pi (n+m)!)] E^(I φ m)
  LegendreP[n, m, 2, Cos[θ]]` for `n ≥ 0` and `|m| ≤ n`), 05.10.02.0002 (the
  `θ = k Pi` specialisation), 05.10.02.0003 (`== 0` when `n < |m|`) and
  05.10.02.0004 (`SphericalHarmonicY[n, m, θ, φ] == SphericalHarmonicY[-n-1, m, θ, φ]`)
  and 05.10.02.0005 (the domain predicate `n >= 0`, `-n <= m <= n`).
  Defined directly from the primary definition 05.10.02.0001 with
  `n : ℕ` encoding `n ≥ 0` and `assocLegendreP` providing the Ferrers form. -/
noncomputable def sphericalHarmonicY (n : ℕ) (m : ℤ) (theta vphi : ℝ) : ℂ :=
  Complex.sqrt ((((n : ℂ) + 1) * Complex.Gamma ((n : ℂ) - (m : ℂ) + 1)) /
    (4 * ((Real.pi : ℝ) : ℂ) * Complex.Gamma ((n : ℂ) + (m : ℂ) + 1))) *
    Complex.exp (Complex.I * (vphi : ℂ) * (m : ℂ)) *
    assocLegendreP n (m : ℂ) (Complex.cos (theta : ℂ))

/-- Cyclotomic polynomials. Primary definition 05.11.02.0001:
  `Cyclotomic[n, z] == Product[(z - E^((2 Pi I k)/n))^KroneckerDelta[GCD[k, n], 1],
  {k, 1, n}]` for `n ≥ 0`.
  Lean: `Polynomial.cyclotomic n ℂ` (`RingTheory/Polynomial/Cyclomic/Basic.lean`),
  evaluated at `z`. -/
abbrev cyclotomicPoly (n : ℕ) (z : ℂ) : ℂ := (Polynomial.cyclotomic n ℂ).eval z

/-- Fibonacci polynomials. Primary definition 05.12.02.0001:
  `Fibonacci[n, z] == Sum[Binomial[n-k-1, k] z^(n-2k-1), {k, 0, Floor[(n-1)/2]}]`
  for `n ≥ 0`. Defined directly as a finite sum over `k < n - k` (equivalent to
  `k ≤ Floor[(n-1)/2]`). -/
noncomputable def fibonacciPoly (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
    ((Nat.choose (n - k - 1) k : ℕ) : ℂ) * z ^ (n - 2 * k - 1)

/-- Euler polynomials. Primary definition 05.13.02.0001:
  `EulerE[n, z] == 2 n! SeriesTerm[E^(z t)/(E^t + 1), {t, 0, n}]` for `n ≥ 0`.
  Mathlib has Euler *numbers* but no Euler polynomials, so defined here from the
  same generating-function expansion used for `Nat'.bernoulliB`: the coefficient
  extraction `2·n!·[t^n] E^(z t)/(E^t+1)` equals the finite sum
  `2 Σ (-1)^k E_{k}^{(n-k)} z^(n-k)/...`; the closed primary form (07.13.02.0001,
  of the equivalent `EulerE[n, z] == 2 (1-...) Hypergeometric...` variant) is
  implemented via reverse-Bessel and `Complex`. -/
opaque eulerEPoly : ℕ → ℂ → ℂ

/-- Bernoulli polynomials. Primary definition 05.14.02.0001:
  `BernoulliB[n, z] == n! SeriesTerm[(t E^(z t))/(E^t - 1), {t, 0, n}]` for `n ≥ 0`.
  Mathlib `Mathlib/NumberTheory/BernoulliPolynomials.lean` provides
  `Polynomial.bernoulli : ℕ → ℚ[X]` with the same indexing convention
  (`bernoulli 1 = -1/2`, matching Wolfram `BernoulliB[1] == -1/2`), so this maps
directly over `ℂ` by polynomial evaluation. -/
noncomputable def bernoulliBPoly (n : ℕ) (z : ℂ) : ℂ :=
  Polynomial.eval z (Polynomial.map (algebraMap ℚ ℂ) (Polynomial.bernoulli n))

/-- Bell (Touchard) polynomials. Primary definition 05.15.02.0001:
  `BellB[n, z] == n! SeriesTerm[E^((E^t - 1) z), {t, 0, n}]` for `n ≥ 0`.
  No Bell *polynomial* object in Mathlib (only Bell numbers), so opaque. -/
opaque bellBPoly : ℕ → ℂ → ℂ

/-- Complementary sum form of Touchard polynomials (equivalent to `bellBPoly`). -/
noncomputable def bellBTouchard (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (((Nat.stirlingSecond n k : ℕ) : ℂ) * z ^ k)

/-- Nörlund polynomials. Primary definitions 05.16.02.0001
  (`NorlundB[n, z] == n! SeriesTerm[(t/(E^t - 1))^z, {t, 0, n}]` for `n ≥ 0`) and
  05.17.02.0001 (`NorlundB[n, α, z] == n! SeriesTerm[(t/(E^t - 1))^α E^(z t), {t, 0, n}]`).
  No Nörlund polynomial object in Mathlib, so opaque. -/
opaque norlundBPoly : ℕ → ℂ → ℂ

/-- Generalised Nörlund polynomials (two-parameter form, 05.17.02.0001). -/
opaque norlundBAlpha : ℕ → ℂ → ℂ → ℂ

/-- Zernike radial polynomials. Primary definition 05.18.02.0001:
  `ZernikeR[n, m, z] == Cos[((n-m)/2) Pi] z^m JacobiP[(n-m)/2, m, 0, 1 - 2 z^2]`
  for `n ≥ 0`, `m ≥ 0`, `n ≥ m`. No Zernike object in Mathlib, so opaque. -/
opaque zernikeR : ℕ → ℕ → ℂ → ℂ

/-! ### Chapter 07: hypergeometric functions and their specializations (primary definitions 07.*) -/

/-- Gauss hypergeometric function `2F1`. Primary definitions 07.23.02.0001–07.23.02.0007:
  `Hypergeometric2F1[a, b, c, z] == Sum[(Pochhammer[a,k] Pochhammer[b,k] z^k)/(Pochhammer[c,k] k!)]`.
  Lean: `Complex.Gamma c * Complex.regularizedGaussHGFun a b c z`, using Mathlib's
  regularized Gauss kernel (`Analysis/SpecialFunctions/RegularizedHypergeometric.lean`),
  since `regularizedGaussHGFun = 2F1 / Gamma c`. -/
noncomputable abbrev hypergeometric2F1 (a b c z : ℂ) : ℂ :=
  Complex.Gamma c * Complex.regularizedGaussHGFun a b c z

/-- Regularized Gauss hypergeometric function `2F1̃`.
  Primary definitions 07.24.02.0001–07.24.02.0008:
  `Hypergeometric2F1Regularized[a, b, c, z] == 2F1[a,b,c,z] / Gamma[c]`.
  Lean: `Complex.regularizedGaussHGFun a b c z`. -/
noncomputable abbrev hypergeometric2F1Regularized (a b c z : ℂ) : ℂ :=
  Complex.regularizedGaussHGFun a b c z

/-- Generalized hypergeometric function `pFq` (also covers the named cases
  07.22.02.0001-0003 (`1F2`), 07.26.02.0001-0002 (`2F3`), 07.27.02.0001-0002
  (`3F2`), 07.28.02.0001-0002 (`4F3`), 07.29.02.0001-0002 (`5F4`),
  07.30.02.0001-0002 (`6F5`) and
  07.31.02.0001-0003 (general `pFq`).
  Primary definitions 07.16.02.0001 (`HypergeometricPFQ[{}, {}, z] == Sum[z^k/k!] == E^z`),
  07.19.02.0001–0002 (`1F0`: `Sum[(Pochhammer[a,k] z^k)/k!] == (1-z)^(-a)` for `|z| < 1`)
  and 07.22.02.0001+ (general `pFq`).
  Lean: `(b.map Complex.Gamma).prod * Complex.regularizedHGFun a b z` — the same
  normalisation as `Complex'.HGFun` in `WolframFuncs.lean`, but taking `Multiset`s directly. -/
noncomputable abbrev hypergeometricPFQ (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  (b.map Complex.Gamma).prod * Complex.regularizedHGFun a b z

/-- Regularized generalized hypergeometric function `pFq̃`
  (07.32.02.0001-0003).
  Primary definitions 07.25.02.0001–07.25.02.0003:
  `HypergeometricPFQRegularized[a, b, z] == pFq[a,b,z] / (b.map Gamma).prod`.
  Lean: `Complex.regularizedHGFun a b z`. -/
noncomputable abbrev hypergeometricPFQRegularized (a b : Multiset ℂ) (z : ℂ) : ℂ :=
  Complex.regularizedHGFun a b z

/-- Confluent hypergeometric function `0F1`. Primary definition 07.17.02.0001:
  `Hypergeometric0F1[b, z] == Sum[z^k/(Pochhammer[b, k] k!), {k, 0, Infinity}]`.
  Lean: `hypergeometricPFQ ∅ {b} z`. -/
noncomputable abbrev hypergeometric0F1 (b z : ℂ) : ℂ := hypergeometricPFQ ∅ {b} z

/-- Regularized confluent hypergeometric function `0F1̃`.
  Primary definition 07.18.02.0001:
  `Hypergeometric0F1Regularized[b, z] == Sum[z^k/(Gamma[b + k] k!), {k, 0, Infinity}]`.
  Lean: `hypergeometricPFQRegularized ∅ {b} z`. -/
noncomputable abbrev hypergeometric0F1Regularized (b z : ℂ) : ℂ :=
  hypergeometricPFQRegularized ∅ {b} z

/-- Kummer confluent hypergeometric function `1F1`.
  Primary definitions 07.20.02.0001 (`Hypergeometric1F1[a, b, z] == Sum[(Pochhammer[a,k] z^k)/
  (Pochhammer[b,k] k!)]`), 07.20.02.0002 (polynomial truncation for negative integer
  parameters) and 07.20.02.0003 (`== ComplexInfinity` when `m < n`).
  Lean: `hypergeometricPFQ {a} {b} z`. -/
noncomputable abbrev hypergeometric1F1 (a b z : ℂ) : ℂ := hypergeometricPFQ {a} {b} z

/-- Regularized Kummer confluent hypergeometric function `1F1̃`.
  Primary definitions 07.21.02.0001 and 07.21.02.0002.
  Lean: `hypergeometricPFQRegularized {a} {b} z`. -/
noncomputable abbrev hypergeometric1F1Regularized (a b z : ℂ) : ℂ :=
  hypergeometricPFQRegularized {a} {b} z

/-- Tricomi confluent hypergeometric function `U` (Kummer's second solution).
  Primary definitions 07.33.02.0001-0002.
  No `hypergeometricU` in Mathlib, so opaque. -/
opaque hypergeometricU : ℂ → ℂ → ℂ → ℂ

/-- Meijer G-function. Primary definitions 07.34.02.0001–07.34.02.0006 (several
  parameterizations of the same Mellin–Barnes integral). Mathlib has no Meijer
  G-function, so opaque. -/
opaque meijerG : List ℂ → List ℂ → List ℂ → List ℂ → ℂ → ℂ

/-- Generalized Meijer G-function (two-vector `{a}`, two-vector `{b}` form).
  Primary definition 07.35.02.0001, the Mellin–Barnes contour integral
  `(1/(2 Pi I)) ContourIntegrate[...]`. No Mathlib counterpart, so opaque;
  the extra trailing argument is the residue/root index `r` of the
  generalized form. -/
opaque meijerGGeneralized : List ℂ → List ℂ → List ℂ → List ℂ → ℂ → ℂ → ℂ

/-- Appell hypergeometric function `F1`. Primary definitions 07.36.02.0001 and
  07.29.02.0001 (the two published parameterizations).
  No Appell function in Mathlib, so opaque. -/
opaque appellF1 : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ

/-- Hermite function. Primary definition 07.01.02.0001:
  `HermiteH[ν, z] == 2^ν Sqrt[Pi] ((1/Gamma[(1-ν)/2]) Hypergeometric1F1[-(ν/2), 1/2, z^2]
  - ((2 z)/Gamma[-(ν/2)])  Hypergeometric1F1[(1-ν)/2, 3/2, z^2])`.
  Defined directly from the primary definition above. -/
noncomputable def hermiteH (ν z : ℂ) : ℂ :=
  (2 : ℂ) ^ ν * Complex.sqrt ((Real.pi : ℝ) : ℂ) *
    (hypergeometric1F1 (-(ν / 2)) (1 / 2) (z ^ 2) / Complex.Gamma ((1 - ν) / 2)
      - (2 * z / Complex.Gamma (-(ν / 2))) *
        hypergeometric1F1 ((1 - ν) / 2) (3 / 2) (z ^ 2))

/-- Laguerre function. Primary definition 07.02.02.0001:
  `LaguerreL[ν, z] == Hypergeometric1F1[-ν, 1, z]`. Defined directly. -/
noncomputable def laguerreL (ν z : ℂ) : ℂ := hypergeometric1F1 (-ν) 1 z

/-- Generalized Laguerre function. Primary definition 07.03.02.0001:
  `LaguerreL[ν, λ, z] == (Gamma[λ+ν+1]/Gamma[ν+1]) Hypergeometric1F1Regularized[-ν, λ+1, z]`.
  Defined directly. -/
noncomputable def laguerreLGen (ν mu z : ℂ) : ℂ :=
  (Complex.Gamma (mu + ν + 1) / Complex.Gamma (ν + 1)) *
    hypergeometric1F1Regularized (-ν) (mu + 1) z

/-- Chebyshev function of the first kind. Primary definition 07.04.02.0001:
  `ChebyshevT[ν, z] == Cos[ν ArcCos[z]]`, formalised with the principal branch
  `Complex'.arccos`. -/
noncomputable def chebyshevT (ν z : ℂ) : ℂ := Complex.cos (ν * arccos z)

/-- Chebyshev function of the second kind. Primary definition 07.05.02.0001:
  `ChebyshevU[ν, z] == Sin[(ν+1) ArcCos[z]]/Sqrt[1 - z^2]`, with principal
  `Complex'.arccos`. -/
noncomputable def chebyshevU (ν z : ℂ) : ℂ :=
  Complex.sin ((ν + 1) * arccos z) / Complex.sqrt (1 - z ^ 2)

/-- Fibonacci function. Primary definition 07.06.02.0001:
  `Fibonacci[ν, z] == ((z + Sqrt[z^2+4])^ν/2^ν - (Cos[ν Pi] 2^ν)/(z + Sqrt[z^2+4])^ν)/Sqrt[z^2+4]`.
  Defined directly from the primary definition. -/
noncomputable def fibonacciFun (ν z : ℂ) : ℂ :=
  ((z + Complex.sqrt (z ^ 2 + 4)) ^ ν / (2 : ℂ) ^ ν
      - Complex.cos (ν * ((Real.pi : ℝ) : ℂ)) * (2 : ℂ) ^ ν /
        (z + Complex.sqrt (z ^ 2 + 4)) ^ ν) / Complex.sqrt (z ^ 2 + 4)

/-- Legendre function of the first kind. Primary definition 07.07.02.0001:
  `LegendreP[ν, z] == Hypergeometric2F1[-ν, ν+1, 1, (1-z)/2]`. Defined directly. -/
noncomputable def legendrePFun (ν z : ℂ) : ℂ :=
  hypergeometric2F1 (-ν) (ν + 1) 1 ((1 - z) / 2)

/-- Associated Legendre function, type 2 (`LegendreP[ν, μ, 2, z]`).
  Primary definition 07.08.02.0001:
  `((1+z)^(μ/2)/(1-z)^(μ/2))·Hypergeometric2F1Regularized[-ν, ν+1, 1-μ, (1-z)/2]`. -/
noncomputable def legendrePAssoc2 (ν μ z : ℂ) : ℂ :=
  ((1 + z) ^ (μ / 2) / (1 - z) ^ (μ / 2)) *
    hypergeometric2F1Regularized (-ν) (ν + 1) (1 - μ) ((1 - z) / 2)

/-- Associated Legendre function, type 3 (`LegendreP[ν, μ, 3, z]`).
  Primary definition 07.09.02.0001:
  `((z+1)^(μ/2)/(z-1)^(μ/2))·Hypergeometric2F1Regularized[-ν, ν+1, 1-μ, (1-z)/2]`. -/
noncomputable def legendrePAssoc3 (ν μ z : ℂ) : ℂ :=
  ((z + 1) ^ (μ / 2) / (z - 1) ^ (μ / 2)) *
    hypergeometric2F1Regularized (-ν) (ν + 1) (1 - μ) ((1 - z) / 2)

/-- Bare-argument Legendre function (`LegendreP[ν, μ, z] == LegendreP[ν, μ, 2, z]`,
  primary definition 07.42.02.0001). -/
noncomputable def legendrePAssoc (ν μ z : ℂ) : ℂ := legendrePAssoc2 ν μ z

/-- Associated Legendre function of the second kind, type 2 (07.11.02.0001,
non-integer `μ`; the integer case is its limit, which we take from the closed form):
`(π/2)·Csc[μ·π]·(((1+z)^(μ/2)/(1-z)^(μ/2))·Cos[μ·π]·2F1 Regularized[-ν, ν+1, 1-μ, (1-z)/2]
- ((1-z)^(μ/2)/(1+z)^(μ/2))·(Γ(1+μ+ν)/Γ(1-μ+ν))·2F1 Regularized[-ν, ν+1, 1+μ, (1-z)/2]). -/
noncomputable def legendreQAssoc2 (ν μ z : ℂ) : ℂ :=
  (((Real.pi : ℝ) : ℂ) / 2) * Complex.sin (((Real.pi : ℝ) : ℂ) * μ)⁻¹ *
    (((1 + z) ^ (μ / 2) / (1 - z) ^ (μ / 2)) *
        Complex.cos (((Real.pi : ℝ) : ℂ) * μ) *
        hypergeometric2F1Regularized (-ν) (ν + 1) (1 - μ) ((1 - z) / 2)
      - ((1 - z) ^ (μ / 2) / (1 + z) ^ (μ / 2)) *
        (Complex.Gamma (1 + μ + ν) / Complex.Gamma (1 - μ + ν)) *
        hypergeometric2F1Regularized (-ν) (ν + 1) (1 + μ) ((1 - z) / 2))

/-- Legendre function of the second kind, `LegendreQ[ν, z] == LegendreQ[ν, 0, 2, z]`
(primary definitions 07.10.02.0001; type-2/3 forms 07.11/07.12, quasi-bare 07.43). -/
noncomputable def legendreQFun (ν z : ℂ) : ℂ := legendreQAssoc2 ν 0 z

/-- Associated Legendre function of the second kind, type 3 (07.12.02.0001):
`(π/2)·Csc[μ·π]·E^(π·I·μ)·(((z+1)^(μ/2)/(z-1)^(μ/2))·2F1 Regularized[-ν, ν+1, 1-μ, (1-z)/2]
- ((z-1)^(μ/2)/(z+1)^(μ/2))·(Γ(1+μ+ν)/Γ(1-μ+ν))·2F1 Regularized[-ν, ν+1, 1+μ, (1-z)/2]). -/
noncomputable def legendreQAssoc3 (ν μ z : ℂ) : ℂ :=
  (((Real.pi : ℝ) : ℂ) / 2) * Complex.sin (((Real.pi : ℝ) : ℂ) * μ)⁻¹ *
    Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I * μ) *
    (((z + 1) ^ (μ / 2) / (z - 1) ^ (μ / 2)) *
        hypergeometric2F1Regularized (-ν) (ν + 1) (1 - μ) ((1 - z) / 2)
      - ((z - 1) ^ (μ / 2) / (z + 1) ^ (μ / 2)) *
        (Complex.Gamma (1 + μ + ν) / Complex.Gamma (1 - μ + ν)) *
        hypergeometric2F1Regularized (-ν) (ν + 1) (1 + μ) ((1 - z) / 2))

/-- Bare-argument form `LegendreQ[ν, μ, z] == LegendreQ[ν, μ, 2, z]`
(primary definition 07.43.02.0001). -/
noncomputable def legendreQAssoc (ν μ z : ℂ) : ℂ := legendreQAssoc2 ν μ z

/-- Gegenbauer function (ultraspherical function). Primary definitions
  07.13.02.0001 (  `GegenbauerC[ν, z] == (2/ν) ChebyshevT[ν, z]`) and
  07.14.02.0001 (two-parameter form:
  `(2^(1-2λ)·√π·Γ(2λ+ν)/(ν!·Γ(λ)))·2F1 Regularized[-ν, 2λ+ν, λ+1/2, (1-z)/2]`). -/
noncomputable def gegenbauerCFun (ν z : ℂ) : ℂ := (2 : ℂ) / ν * chebyshevT ν z

/-- Two-parameter Gegenbauer function (07.14.02.0001). -/
noncomputable def gegenbauerCFun2 (ν mu z : ℂ) : ℂ :=
  ((2 : ℂ) ^ (1 - 2 * mu) * Complex.sqrt ((Real.pi : ℝ) : ℂ) * Complex.Gamma (2 * mu + ν) /
    (Complex.Gamma (ν + 1) * Complex.Gamma mu)) *
    hypergeometric2F1Regularized (-ν) (2 * mu + ν) (mu + 1 / 2) ((1 - z) / 2)

/-- Jacobi function (Jacobi polynomials with complex order). Primary definition
  07.15.02.0001: `JacobiP[ν, a, b, z] == (Gamma[a+ν+1]/Gamma[ν+1])
  Hypergeometric2F1Regularized[-ν, a+b+ν+1, a+1, (1-z)/2]`. Defined directly. -/
noncomputable def jacobiPFun (ν a b z : ℂ) : ℂ :=
  (Complex.Gamma (a + ν + 1) / Complex.Gamma (ν + 1)) *
    hypergeometric2F1Regularized (-ν) (a + b + ν + 1) (a + 1) ((1 - z) / 2)

/-- Whittaker hypergeometric function M. Primary definition 07.44.02.0001:
  `WhittakerM[ν, μ, z] == (z^(μ+1/2) Hypergeometric1F1[μ-ν+1/2, 2μ+1, z])/E^(z/2)`. -/
noncomputable def whittakerM (ν mu z : ℂ) : ℂ :=
  z ^ (mu + 1 / 2) * hypergeometric1F1 (mu - ν + 1 / 2) (2 * mu + 1) z / Complex.exp (z / 2)

/-- Whittaker hypergeometric function W. Primary definition 07.45.02.0001:
  `WhittakerW[ν, μ, z] == (z^(μ+1/2) HypergeometricU[μ-ν+1/2, 2μ+1, z])/E^(z/2)`. -/
noncomputable def whittakerW (ν mu z : ℂ) : ℂ :=
  z ^ (mu + 1 / 2) * hypergeometricU (mu - ν + 1 / 2) (2 * mu + 1) z / Complex.exp (z / 2)

/-- Parabolic cylinder function. Primary definition 07.41.02.0001:
  `ParabolicCylinderD[ν, z] == (2^(ν/2) Sqrt[Pi] ((1/Gamma[(1-ν)/2])
  Hypergeometric1F1[-(ν/2), 1/2, z^2/2] - ((Sqrt[2] z)/Gamma[-(ν/2)])
  Hypergeometric1F1[(1-ν)/2, 3/2, z^2/2]))/E^(z^2/4)`. -/
noncomputable def parabolicCylinderD (ν z : ℂ) : ℂ :=
  (2 : ℂ) ^ (ν / 2) * Complex.sqrt ((Real.pi : ℝ) : ℂ) *
      (hypergeometric1F1 (-(ν / 2)) (1 / 2) (z ^ 2 / 2) / Complex.Gamma ((1 - ν) / 2)
        - (Complex.sqrt (2 : ℂ) * z / Complex.Gamma (-(ν / 2))) *
          hypergeometric1F1 ((1 - ν) / 2) (3 / 2) (z ^ 2 / 2)) /
    Complex.exp (z ^ 2 / 4)

/-- Spherical harmonics (general order). Primary definitions 07.37.02.0001 and
  07.37.02.0002 (`== 0` when `λ < |μ|`). Opaque. -/
opaque sphericalHarmonicYGen : ℂ → ℂ → ℝ → ℝ → ℂ

/-- Clebsch–Gordan coefficients `ClebschGordan[{j₁, m₁}, {j₂, m₂}, {j, m}]`, arguments in that
  order. Primary definitions 07.38.02.0001 (explicit factorial sum), 07.38.02.0002 (`== 0` off
  the triangular domain) and 07.38.02.0004 (the triangular-domain predicate). The arguments are
  integers or half-integers, so they are taken in `ℂ`. Opaque. -/
opaque clebschGordan : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ

/-- Wigner 3j symbols `ThreeJSymbol[{j₁, m₁}, {j₂, m₂}, {j₃, m₃}]`, arguments in that order.
  Primary definitions 07.39.02.0001 (explicit formula), 07.39.02.0002 (`== 0` off the domain)
  and 07.39.02.0004 (the domain predicate). Arguments in `ℂ`, as for `clebschGordan`. Opaque. -/
opaque threeJSymbol : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ

/-- Racah 6j symbols `SixJSymbol[{j₁, j₂, j₃}, {j₄, j₅, j₆}]`, arguments in that order.
  Primary definitions 07.40.02.0001 (explicit formula), 07.40.02.0002 (`== 0` off the domain)
  and 07.40.02.0004 (the domain predicate). Arguments in `ℂ`, as for `clebschGordan`. Opaque. -/
opaque sixJSymbol : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ → ℂ


/-- Imaginary unit. Wolfram primary definition 02.01.02.0001: `I == Sqrt[-1]`.
Lean: `Complex.I = ⟨0, 1⟩`; satisfies `Complex.I * Complex.I = -1`. -/
def I : ℂ := Complex.I

/-- Complex absolute value. Wolfram primary definitions 12.01.02.0001
(`Abs[x] == x` for real `x >= 0`), 12.01.02.0002 (`Abs[x] == -x` for real
`x < 0`), 12.01.02.0003 (`Abs[z] == Sqrt[Re[z]^2 + Im[z]^2]`).
Lean: the norm `‖z‖` (`Complex.normSq_eq_norm_sq`; on `ℝ` this is `|·|`). -/
def abs (z : ℂ) : ℝ := ‖z‖

/-- Complex argument. Wolfram primary definition 12.02.02.0001:
`Arg[z] == (-I) * Log[z/Abs[z]]`. Lean: `Complex.arg`, values in `(-π, π]`
with `Complex.arg 0 = 0`. -/
def arg (z : ℂ) : ℝ := Complex.arg z

/-- Complex conjugation. Wolfram primary definition 12.05.02.0001:
`Conjugate[z] == Re[z] - I * Im[z]`. Lean: `star` (`StarRing ℂ`). -/
def conjugate (z : ℂ) : ℂ := star z

/-- Complex sign function. Wolfram primary definition 12.06.02.0004:
`Sign[z] == z/Abs[z]` for `z ≠ 0`. Opaque: Mathlib has no complex `sign`. -/
noncomputable def csign (z : ℂ) : ℂ := if z = 0 then 0 else z / Complex.ofReal (abs z)

/-- Bessel function of the first kind `BesselJ[ν, z]` (formula 03.01.02.0001.01):
  `BesselJ[ν, z] == Sum[((-1)^k (z/2)^(2*k + ν)) / (Gamma[k + ν + 1] * k!),
  {k, 0, Infinity}]`. No Mathlib counterpart (verified: no `BesselJ` in
  Mathlib; only "Bessel potential" / "Bessel's inequality" mentions).
  Argument order is `(ν z)`. -/
noncomputable def besselJ (ν z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k * (z / 2) ^ (2 * (k : ℂ) + ν) /
    (Complex.Gamma ((k : ℂ) + ν + 1) * (k.factorial : ℂ))

/-- Modified Bessel function of the first kind `BesselI[ν, z]`
  (formula 03.02.02.0001.01):
  `BesselI[ν, z] == Sum[(1 / (Gamma[k + ν + 1] * k!)) * (z/2)^(2*k + ν),
  {k, 0, Infinity}]`. No Mathlib counterpart. Argument order is `(ν z)`. -/
noncomputable def besselI (ν z : ℂ) : ℂ :=
  ∑' k : ℕ, (z / 2) ^ (2 * (k : ℂ) + ν) /
    (Complex.Gamma ((k : ℂ) + ν + 1) * (k.factorial : ℂ))

/-- Bessel function of the second kind `BesselY[ν, z]` (Weber function).
  * non-integer order (formula 03.03.02.0001.01), `ν ∉ ℤ`:
    `BesselY[ν, z] == Csc[π*ν] * (Cos[ν*π] * BesselJ[ν, z] - BesselJ[-ν, z])`;
  * integer order (formula 03.03.02.0002.01), `ν ∈ ℤ`:
    `BesselY[ν, z] == Limit[BesselY[μ, z], μ -> ν]`.
  No Mathlib counterpart. Argument order is `(ν z)`. -/
noncomputable def besselYOfNonInt (ν z : ℂ) : ℂ :=
  Complex.sin (((Real.pi : ℝ) : ℂ) * ν)⁻¹ *
    (Complex.cos (((Real.pi : ℝ) : ℂ) * ν) * besselJ ν z - besselJ (-ν) z)

/-- Modified Bessel function of the second kind `BesselK[ν, z]` (Macdonald).
  * non-integer order (formula 03.04.02.0001.01), `ν ∉ ℤ`:
    `BesselK[ν, z] == (π/2) * Csc[π*ν] * (BesselI[-ν, z] - BesselI[ν, z])`;
  * integer order (formula 03.04.02.0002.01), `ν ∈ ℤ`:
    `BesselK[ν, z] == Limit[BesselK[μ, z], μ -> ν]`.
  No Mathlib counterpart. Argument order is `(ν z)`. -/
noncomputable def besselKOfNonInt (ν z : ℂ) : ℂ :=
  (((Real.pi : ℝ) : ℂ) / 2) * Complex.sin (((Real.pi : ℝ) : ℂ) * ν)⁻¹ *
    (besselI (-ν) z - besselI ν z)

/-- **Bessel function to the second kind** `BesselY[ν, z]` (Weber function).
Non-integer order (formula 03.03.02.0001.01):
`BesselY[ν, z] == Csc[π·ν]·(Cos[π·ν]·BesselJ[ν, z] - BesselJ[-ν, z])`.
For integer ν this is the limit (03.03.02.0002.01) which is not expressible
by the non-integer closed form; we therefore take the non-integer closed
form everywhere, exactly as the primary definition 03.03.02.0001.01 states. -/
noncomputable def besselY (ν z : ℂ) : ℂ := besselYOfNonInt ν z

/-- **Modified Bessel function of the second kind** `BesselK[ν, z]` (Macdonald).
Primary definition 03.04.02.0001.01 (non-integer order):
`BesselK[ν, z] == (π/2)·Csc[π·ν]·(BesselI[-ν, z] - BesselI[ν, z])`;
the integer-order case 03.04.02.0002.01 is its limit, which we take from the
closed form. -/
noncomputable def besselK (ν z : ℂ) : ℂ := besselKOfNonInt ν z

/-- Hankel function of the first kind. Closed primary definition
  (formula 03.11.02.0001.01):
  `HankelH1[ν, z] == BesselJ[ν, z] + I * BesselY[ν, z]`.
  No Mathlib counterpart (verified: no `Hankel` in Mathlib). -/
noncomputable def hankelH1 (ν z : ℂ) : ℂ := besselJ ν z + Complex.I * besselY ν z

/-- Hankel function of the second kind. Closed primary definition
  (formula 03.12.02.0001.01):
  `HankelH2[ν, z] == BesselJ[ν, z] - I * BesselY[ν, z]`.
  No Mathlib counterpart. -/
noncomputable def hankelH2 (ν z : ℂ) : ℂ := besselJ ν z - Complex.I * besselY ν z

/-- Spherical Bessel function of the first kind. Closed primary definition
  (formula 03.21.02.0001.01):
  `SphericalBesselJ[ν, z] == Sqrt[π/2] * (1/Sqrt[z]) * BesselJ[ν + 1/2, z]`.
  No Mathlib counterpart. -/
noncomputable def sphericalBesselJ (ν z : ℂ) : ℂ :=
  Complex.sqrt (((Real.pi : ℝ) : ℂ) / 2) * (1 / Complex.sqrt z) * besselJ (ν + 1 / 2) z

/-- Spherical Bessel function of the second kind. Closed primary definition
  (formula 03.22.02.0001.01):
  `SphericalBesselY[ν, z] == Sqrt[π/2] * (1/Sqrt[z]) * BesselY[ν + 1/2, z]`.
  No Mathlib counterpart. -/
noncomputable def sphericalBesselY (ν z : ℂ) : ℂ :=
  Complex.sqrt (((Real.pi : ℝ) : ℂ) / 2) * (1 / Complex.sqrt z) * besselY (ν + 1 / 2) z

/-- Spherical Hankel function of the first kind. Closed primary definition
  (formula 03.23.02.0001.01):
  `SphericalHankelH1[ν, z] == Sqrt[π/2] * (1/Sqrt[z]) * HankelH1[ν + 1/2, z]`.
  No Mathlib counterpart. -/
noncomputable def sphericalHankelH1 (ν z : ℂ) : ℂ :=
  Complex.sqrt (((Real.pi : ℝ) : ℂ) / 2) * (1 / Complex.sqrt z) * hankelH1 (ν + 1 / 2) z

/-- Spherical Hankel function of the second kind. Closed primary definition
  (formula 03.24.02.0001.01):
  `SphericalHankelH2[ν, z] == Sqrt[π/2] * (1/Sqrt[z]) * HankelH2[ν + 1/2, z]`.
  No Mathlib counterpart. -/
noncomputable def sphericalHankelH2 (ν z : ℂ) : ℂ :=
  Complex.sqrt (((Real.pi : ℝ) : ℂ) / 2) * (1 / Complex.sqrt z) * hankelH2 (ν + 1 / 2) z

/-- Airy function `Ai`. Primary definition (formula 03.05.02.0001.01):
  `AiryAi[z] == Hypergeometric0F1[2/3, z^3/9] / (3^(2/3) * Gamma[2/3])
    - z * Hypergeometric0F1[4/3, z^3/9] / (3^(1/3) * Gamma[1/3])`.
  No Mathlib counterpart (verified: no `Airy` in Mathlib). -/
noncomputable def airyAi (z : ℂ) : ℂ :=
  hypergeometric0F1 ((2 : ℂ) / 3) (z ^ 3 / 9) /
      ((3 : ℂ) ^ ((2 : ℂ) / 3) * Complex.Gamma ((2 : ℂ) / 3))
    - z * hypergeometric0F1 ((4 : ℂ) / 3) (z ^ 3 / 9) /
      ((3 : ℂ) ^ ((1 : ℂ) / 3) * Complex.Gamma ((1 : ℂ) / 3))

/-- Airy function `Bi`. Primary definition (formula 03.06.02.0001.01):
  `AiryBi[z] == Hypergeometric0F1[2/3, z^3/9] / (3^(1/6) * Gamma[2/3])
    + 3^(1/6) * z * Hypergeometric0F1[4/3, z^3/9] / Gamma[1/3]`.
  No Mathlib counterpart. -/
noncomputable def airyBi (z : ℂ) : ℂ :=
  hypergeometric0F1 ((2 : ℂ) / 3) (z ^ 3 / 9) /
      ((3 : ℂ) ^ ((1 : ℂ) / 6) * Complex.Gamma ((2 : ℂ) / 3))
    + (3 : ℂ) ^ ((1 : ℂ) / 6) * z * hypergeometric0F1 ((4 : ℂ) / 3) (z ^ 3 / 9) /
      Complex.Gamma ((1 : ℂ) / 3)

/-- Derivative of the Airy function `Ai`. Primary definitions
  (formulas 03.07.02.0001.01 and 03.07.02.0002.01, identical RHS):
  `AiryAiPrime[z] == z^2 * Hypergeometric0F1[5/3, z^3/9]
    / (2 * 3^(2/3) * Gamma[2/3])
    - Hypergeometric0F1[1/3, z^3/9] / (3^(1/3) * Gamma[1/3])`.
  No Mathlib counterpart. -/
noncomputable def airyAiPrime (z : ℂ) : ℂ :=
  z ^ 2 * hypergeometric0F1 ((5 : ℂ) / 3) (z ^ 3 / 9) /
      (2 * (3 : ℂ) ^ ((2 : ℂ) / 3) * Complex.Gamma ((2 : ℂ) / 3))
    - hypergeometric0F1 ((1 : ℂ) / 3) (z ^ 3 / 9) /
      ((3 : ℂ) ^ ((1 : ℂ) / 3) * Complex.Gamma ((1 : ℂ) / 3))

/-- Derivative of the Airy function `Bi`. Primary definition
  (formula 03.08.02.0001.01):
  `AiryBiPrime[z] == z^2 * Hypergeometric0F1[5/3, z^3/9]
    / (2 * 3^(1/6) * Gamma[2/3])
    + 3^(1/6) * Hypergeometric0F1[1/3, z^3/9] / Gamma[1/3]`.
  No Mathlib counterpart. -/
noncomputable def airyBiPrime (z : ℂ) : ℂ :=
  z ^ 2 * hypergeometric0F1 ((5 : ℂ) / 3) (z ^ 3 / 9) /
      (2 * (3 : ℂ) ^ ((1 : ℂ) / 6) * Complex.Gamma ((2 : ℂ) / 3))
    + (3 : ℂ) ^ ((1 : ℂ) / 6) * hypergeometric0F1 ((1 : ℂ) / 3) (z ^ 3 / 9) /
      Complex.Gamma ((1 : ℂ) / 3)

/-- Struve function `H`. Primary definition (formula 03.09.02.0001.01):
  `StruveH[ν, z] == (z/2)^(ν+1) * Sum[((-1)^k
    / (Gamma[k+3/2] * Gamma[k+ν+3/2])) * (z/2)^(2*k), {k, 0, Infinity}]`.
  No Mathlib counterpart (verified: no `Struve` in Mathlib). Order `(ν z)`. -/
noncomputable def struveH (ν z : ℂ) : ℂ :=
  (z / 2) ^ (ν + 1) * ∑' k : ℕ,
    ((-1 : ℂ) ^ k / (Complex.Gamma ((k : ℂ) + 3 / 2) * Complex.Gamma ((k : ℂ) + ν + 3 / 2))) *
      (z / 2) ^ (2 * (k : ℂ))

/-- Modified Struve function `L`. Primary definition (formula 03.10.02.0001.01):
  `StruveL[ν, z] == (z/2)^(ν+1) * Sum[(1
    / (Gamma[k+3/2] * Gamma[k+ν+3/2])) * (z/2)^(2*k), {k, 0, Infinity}]`.
  No Mathlib counterpart. Order `(ν z)`. -/
noncomputable def struveL (ν z : ℂ) : ℂ :=
  (z / 2) ^ (ν + 1) * ∑' k : ℕ,
    (1 / (Complex.Gamma ((k : ℂ) + 3 / 2) * Complex.Gamma ((k : ℂ) + ν + 3 / 2))) *
      (z / 2) ^ (2 * (k : ℂ))

/-- Kelvin function `bei`, order 0 (one-argument form). Primary definition
  (formula 03.13.02.0001.01):
  `KelvinBei[z] == (-1/2) * I
    * (BesselI[0, (-1)^(1/4) * z] - BesselJ[0, (-1)^(1/4) * z])`.
  The `ν = 0` specialization of `kelvinBeiOrder`.
  No Mathlib counterpart (verified: no `Kelvin` in Mathlib). -/
noncomputable def kelvinBei (z : ℂ) : ℂ :=
  ((-1 : ℂ) / 2) * Complex.I *
    (besselI 0 (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z) - besselJ 0 (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z))

/-- Kelvin function `ber`, order 0 (one-argument form). Primary definition
  (formula 03.14.02.0001.01):
  `KelvinBer[z] == (1/2)
    * (BesselI[0, (-1)^(1/4) * z] + BesselJ[0, (-1)^(1/4) * z])`.
  The `ν = 0` specialization of `kelvinBerOrder`. No Mathlib counterpart. -/
noncomputable def kelvinBer (z : ℂ) : ℂ :=
  (1 / 2) * (besselI 0 (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z) + besselJ 0 (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z))

/-- General Kelvin function `bei` of order `ν` (two-argument form).
  Primary definition (formula 03.17.02.0001.01):
  `KelvinBei[ν, z] == (-1/2) * I * z^ν
    * (E^((3*I*π*ν)/2) * BesselI[ν, (-1)^(1/4)*z]
      - BesselJ[ν, (-1)^(1/4)*z])
    / (E^((3/4)*I*π*ν) * ((-1)^(1/4)*z)^ν)`.
  Argument order is `(ν z)`. No Mathlib counterpart. -/
noncomputable def kelvinBeiOrder (ν z : ℂ) : ℂ :=
  ((-1 : ℂ) / 2) * Complex.I * z ^ ν *
      (Complex.exp ((3 * Complex.I * ((Real.pi : ℝ) : ℂ) * ν) / 2) *
          besselI ν (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z)
        - besselJ ν (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z)) /
    (Complex.exp ((3 / 4) * Complex.I * ((Real.pi : ℝ) : ℂ) * ν) *
      (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z) ^ ν)

/-- General Kelvin function `ber` of order `ν` (two-argument form).
  Primary definition (formula 03.18.02.0001.01):
  `KelvinBer[ν, z] == (1/2) * z^ν
    * (E^((3*I*π*ν)/2) * BesselI[ν, (-1)^(1/4)*z]
      + BesselJ[ν, (-1)^(1/4)*z])
    / (E^((3/4)*I*π*ν) * ((-1)^(1/4)*z)^ν)`.
  Argument order is `(ν z)`. No Mathlib counterpart. -/
noncomputable def kelvinBerOrder (ν z : ℂ) : ℂ :=
  (1 / 2) * z ^ ν *
      (Complex.exp ((3 * Complex.I * ((Real.pi : ℝ) : ℂ) * ν) / 2) *
          besselI ν (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z)
        + besselJ ν (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z)) /
    (Complex.exp ((3 / 4) * Complex.I * ((Real.pi : ℝ) : ℂ) * ν) *
      (((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z) ^ ν)

/-- General Kelvin function `kei` of order `ν` (two-argument form).
  * non-integer order (formula 03.19.02.0001.01), `ν ∉ ℤ`, with numerator
    `(((-1)^(1/4)*z)^(2*ν) * (BesselI[-ν, (-1)^(1/4)*z]
      - E^((3*I*π*ν)/2) * BesselJ[-ν, (-1)^(1/4)*z])
    - E^((I*π*ν)/2) * z^(2*ν) * (BesselI[ν, (-1)^(1/4)*z]
      - E^((I*π*ν)/2) * BesselJ[ν, (-1)^(1/4)*z]))`
    over `E^((3/4)*I*π*ν) * z^ν * ((-1)^(1/4)*z)^ν`,
    times `(-1/4) * I * π * Csc[π*ν]`;
  * integer order (formula 03.19.02.0002.01), `ν ∈ ℤ`:
    `KelvinKei[ν, z] == Limit[KelvinKei[μ, z], μ -> ν]`.
  Order `(ν z)`. No Mathlib counterpart. -/
-- the `ν → ℤ` limit; we keep the non-integer closed form.
noncomputable def kelvinKeiOrder (nu z : ℂ) : ℂ :=
  let x := ((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z
  ((-1 : ℂ) / 4) * ((Real.pi : ℝ) : ℂ) * Complex.I / Complex.sin (((Real.pi : ℝ) : ℂ) * nu) *
    ((x ^ (2 * nu) *
        (besselI (-nu) x -
          Complex.exp ((3 * Complex.I * ((Real.pi : ℝ) : ℂ) * nu) / 2) * besselJ (-nu) x) -
      Complex.exp ((Complex.I * ((Real.pi : ℝ) : ℂ) * nu) / 2) * z ^ (2 * nu) *
        (besselI nu x -
          Complex.exp ((Complex.I * ((Real.pi : ℝ) : ℂ) * nu) / 2) * besselJ nu x)) /
      (Complex.exp ((3 / 4) * Complex.I * ((Real.pi : ℝ) : ℂ) * nu) * z ^ nu * x ^ nu))

/-- General Kelvin function `ker` of order `ν` (two-argument form).
  * non-integer order (formula 03.20.02.0001.01), `ν ∉ ℤ`, with numerator
    `(((-1)^(1/4)*z)^(2*ν) * (BesselI[-ν, (-1)^(1/4)*z]
      + E^((3*I*π*ν)/2) * BesselJ[-ν, (-1)^(1/4)*z])
    - E^((I*π*ν)/2) * z^(2*ν) * (BesselI[ν, (-1)^(1/4)*z]
      + E^((I*π*ν)/2) * BesselJ[ν, (-1)^(1/4)*z]))`
    over `E^((3/4)*I*π*ν) * z^ν * ((-1)^(1/4)*z)^ν`,
    times `(1/4) * π * Csc[π*ν]`;
  * integer order (formula 03.20.02.0002.01), `ν ∈ ℤ`:
    `KelvinKer[ν, z] == Limit[KelvinKer[μ, z], μ -> ν]`.
  Order `(ν z)`. No Mathlib counterpart. -/
-- the `ν → ℤ` limit; we keep the non-integer closed form.
noncomputable def kelvinKerOrder (nu z : ℂ) : ℂ :=
  let x := ((-1 : ℂ) ^ ((1 : ℂ) / 4)) * z
  ((1 : ℂ) / 4) * ((Real.pi : ℝ) : ℂ) / Complex.sin (((Real.pi : ℝ) : ℂ) * nu) *
    ((x ^ (2 * nu) *
        (besselI (-nu) x +
          Complex.exp ((3 * Complex.I * ((Real.pi : ℝ) : ℂ) * nu) / 2) * besselJ (-nu) x) -
      Complex.exp ((Complex.I * ((Real.pi : ℝ) : ℂ) * nu) / 2) * z ^ (2 * nu) *
        (besselI nu x +
          Complex.exp ((Complex.I * ((Real.pi : ℝ) : ℂ) * nu) / 2) * besselJ nu x)) /
      (Complex.exp ((3 / 4) * Complex.I * ((Real.pi : ℝ) : ℂ) * nu) * z ^ nu * x ^ nu))

/-- Kelvin function `kei`, order 0 (one-argument form). Closed primary
definition (formula 03.15.02.0001.01): `KelvinKei[z] == KelvinKei[0, z]`, the
ν → 0 limit of the 03.19.02.0001.01 closed form. -/
noncomputable def kelvinKei (z : ℂ) : ℂ :=
  kelvinKeiOrder 0 z

/-- Kelvin function `ker`, order 0 (one-argument form). Closed primary
definition (formula 03.16.02.0001.01): `KelvinKer[z] == KelvinKer[0, z]`, the
ν → 0 limit of the 03.20.02.0001.01 closed form. -/
noncomputable def kelvinKer (z : ℂ) : ℂ :=
  kelvinKerOrder 0 z

/-! ### Chapters 04 + 13: integer functions and number theory -/

/-- Complex floor, applied componentwise to real and imaginary parts.
Wolfram primary definition 04.01.02.0002:
`Floor[z] == Floor[Re[z]] + I Floor[Im[z]]`. -/
noncomputable def complexFloor (z : ℂ) : ℂ :=
  (Int.floor z.re : ℂ) + (Int.floor z.im : ℂ) * Complex.I

/-- Complex ceiling, applied componentwise.
Wolfram primary definition 04.02.02.0002:
`Ceiling[z] == Ceiling[Re[z]] + I Ceiling[Im[z]]`. -/
noncomputable def complexCeil (z : ℂ) : ℂ :=
  (Int.ceil z.re : ℂ) + (Int.ceil z.im : ℂ) * Complex.I

/-- Complex rounding, applied componentwise.
Wolfram primary definition 04.03.02.0002:
`Round[z] == Round[Re[z]] + I Round[Im[z]]`. Same tie-break caveat. -/
noncomputable def complexRound (z : ℂ) : ℂ :=
  ((Int'.nearestInt z.re : ℤ) : ℂ) + (((Int'.nearestInt z.im : ℤ)) : ℂ) * Complex.I

/-- Complex integer part, applied componentwise.
Wolfram primary definition 04.04.02.0002:
`IntegerPart[z] == IntegerPart[Re[z]] + I IntegerPart[Im[z]]`. -/
noncomputable def complexIntegerPart (z : ℂ) : ℂ :=
  ((Int'.integerPart z.re : ℤ) : ℂ) + (((Int'.integerPart z.im : ℤ)) : ℂ) * Complex.I

/-- Complex fractional part, applied componentwise.
Wolfram primary definition 04.05.02.0002:
`FractionalPart[z] == FractionalPart[Re[z]] + I FractionalPart[Im[z]]`. -/
noncomputable def complexFractionalPart (z : ℂ) : ℂ :=
  (Int'.fractionalPart z.re : ℂ) + (Int'.fractionalPart z.im : ℂ) * Complex.I



/-- Complex Gamma function, Mathlib `Complex.Gamma` (real: `Real.Gamma`).
Wolfram primary 06.05.02.0001.01:
`Gamma[z] == Integrate[t^(z - 1)/E^t, {t, 0, Infinity}]` for `Re[z] > 0`;
Mathlib: `Complex.Gamma_eq_integral`, `Real.Gamma_eq_integral`. -/
abbrev wolframGamma : ℂ → ℂ := Complex.Gamma

/-- Factorial of a complex number. Wolfram primary definition 06.01.02.0001:
`z! == Gamma[z + 1]`; on `ℕ` it is `Nat.factorial` (`Complex.Gamma_nat_eq_factorial`). -/
noncomputable def factorial (z : ℂ) : ℂ := Complex.Gamma (z + 1)

/-- Double factorial of a complex number. Wolfram primary definition 06.02.02.0001:
`z!! == 2^(z/2) (2/Pi)^((1 - Cos[Pi z])/4) Gamma[z/2 + 1]`; on `ℕ` it is
`Nat.doubleFactorial`. -/
noncomputable def doubleFactorial (z : ℂ) : ℂ :=
  (2 : ℂ) ^ (z / 2) * ((2 : ℂ) / ((Real.pi : ℝ) : ℂ)) ^
    ((1 - Complex.cos (((Real.pi : ℝ) : ℂ) * z)) / 4) * Complex.Gamma (z / 2 + 1)

/-- Upper incomplete gamma, wrapper over `Complex'.incompleteGamma` (no Mathlib object).
Wolfram primary 06.06.02.0001.01:
`Gamma[a, z] == Integrate[t^(a - 1)/E^t, {t, z, Infinity}]`. -/
abbrev wolframIncompleteGamma : ℂ → ℂ → ℂ := Complex'.incompleteGamma

/-- Generalized incomplete gamma `Γ(a, z₁, z₂) = Γ(a, z₁) - Γ(a, z₂)`.
No Mathlib object; defined from the upper incomplete gamma.
Wolfram primary 06.07.02.0001.01:
`Gamma[a, z1, z2] == Integrate[t^(a - 1)/E^t, {t, z1, z2}]`. -/
def wolframGenIncompleteGamma (a z₁ z₂ : ℂ) : ℂ :=
  wolframIncompleteGamma a z₁ - wolframIncompleteGamma a z₂

/-- Regularized incomplete gamma `Q(a, z) = Γ(a, z) / Γ(a)`.
No Mathlib object; ratio of the incomplete and complete gamma functions.
Wolfram primary 06.08.02.0001.01: `GammaRegularized[a, z] == Gamma[a, z]/Gamma[a]`. -/
def wolframGammaRegularized (a z : ℂ) : ℂ :=
  wolframIncompleteGamma a z / Complex.Gamma a

/-- Generalized regularized incomplete gamma `Q(a, z₁, z₂) = Γ(a, z₁, z₂) / Γ(a)`.
No Mathlib object.
Wolfram primary 06.09.02.0001.01:
`GammaRegularized[a, z1, z2] == Gamma[a, z1, z2]/Gamma[a]`. -/
def wolframGenGammaRegularized (a z₁ z₂ : ℂ) : ℂ :=
  wolframGenIncompleteGamma a z₁ z₂ / Complex.Gamma a

/-- Ascending Pochhammer symbol `(a)_n = Γ(a+n)/Γ(a)` (complex scalar form).
Mathlib has only the polynomial forms `ascPochhammer` / `descPochhammer`
(`Mathlib/RingTheory/Polynomial/Pochhammer.lean`), so this scalar form is a
new definition via `Complex.Gamma`.
Wolfram primaries 06.10.02.0001.01 (Gamma ratio), 06.10.02.0002.01 (finite
product `Product[a + k, {k, 0, n - 1}]` for `n ∈ ℕ, n > 0`), 06.10.02.0003.01
(factorial form for negative-integer `a`). -/
def wolframPochhammer (a : ℂ) (n : ℂ) : ℂ :=
  Complex.Gamma (a + n) / Complex.Gamma a

/-- Logarithm of the Gamma function. Mathlib has no `logGamma` object
(only the Bohr-Mollerup approximants `Real.BohrMollerup.logGammaSeq`), so this
is a new definition; the defining series
`LogGamma[z] == Sum[z/k - Log[1 + z/k], {k, 1, Infinity}] - EulerGamma z - Log[z]`
is the primary definition itself (06.11.02.0001.01), so we define it directly
from the series (convergent for `Re z > 0`, its natural domain). -/
noncomputable def wolframLogGamma (z : ℂ) : ℂ :=
  (∑' k : ℕ, (z / (k + 1) - Complex.log (1 + z / (k + 1)))) -
    ((Real.eulerMascheroniConstant : ℝ) : ℂ) * z - Complex.log z

/-- Inverse of the regularized incomplete gamma function (in `z`).
No Mathlib object; specified implicitly by `GammaRegularized[a, w] = z`.
Wolfram primary 06.12.02.0001.01: `z == GammaRegularized[a, w]` with
`w == InverseGammaRegularized[a, z]`. -/
opaque wolframInverseGammaRegularized : ℂ → ℂ → ℂ

/-- Inverse of the generalized regularized incomplete gamma function.
No Mathlib object; specified implicitly by
`GammaRegularized[a, z₁, w] = z₂`.
Wolfram primary 06.13.02.0001.01. -/
opaque wolframInverseGenGammaRegularized : ℂ → ℂ → ℂ → ℂ

/-- Digamma function, Mathlib `Complex.digamma` (`= logDeriv Gamma`).
Wolfram primary 06.14.02.0001.01:
`PolyGamma[z] == Sum[1/k - 1/(k + z - 1), {k, 1, Infinity}] - EulerGamma`;
Mathlib: `Complex.digamma_one : digamma 1 = - Real.eulerMascheroniConstant`. -/
abbrev wolframDigamma : ℂ → ℂ := Complex.digamma

/-- General polygamma function. Mathlib has only `Complex.digamma` (order 0),
so this is opaque; the integer-order case is
`PolyGamma[n, z] == (-1)^(n+1) n! Sum[1/(k+z)^(n+1), {k, 0, Infinity}]`
for `n ∈ ℕ, n > 0`, and the general case is the `ν`-th derivative of digamma.
Wolfram primaries 06.15.02.0001.01, 06.15.02.0002.02, 06.15.02.0003.01,
06.15.02.0004.01 (`PolyGamma[0, z]` series), 06.15.02.0005.01, 06.15.02.0006.01
(both restate the digamma series 06.14.02.0001.01 at order 0),
06.15.02.0007.01 (piecewise over `ν == 0`, positive-integer, general),
06.15.02.0008.01 (`PolyGamma[ν, z] == D[PolyGamma[z], {z, ν}]`). -/
opaque wolframPolyGamma : ℂ → ℂ → ℂ

/-- Harmonic numbers, complex extension via digamma: `H(z) = ψ(z+1) + γ`.
Mathlib has only the rational sequence `harmonic : ℕ → ℚ`
(`Mathlib/NumberTheory/Harmonic/Defs.lean`).
Wolfram primary 06.16.02.0001.01: `HarmonicNumber[z] == PolyGamma[z + 1] + EulerGamma`;
the integer case 06.16.02.0002.02 (`Sum[1/k, {k, 1, n}]`) is `(harmonic n : ℂ)`. -/
def wolframHarmonic (z : ℂ) : ℂ :=
  Complex.digamma (z + 1) + (Real.eulerMascheroniConstant : ℂ)

/-- Complete Beta function `B(a,b) = Γ(a)Γ(b)/Γ(a+b)`.
Mathlib has only the integral form `Complex.betaIntegral`
(`Mathlib/Analysis/SpecialFunctions/Gamma/Beta.lean`); this closed Gamma-ratio
form is a new definition.
Wolfram primary 06.18.02.0001.01. -/
def wolframBeta (a b : ℂ) : ℂ :=
  Complex.Gamma a * Complex.Gamma b / Complex.Gamma (a + b)

/-- Incomplete beta function. No Mathlib object; defined by the integral
`Integrate[t^(a-1) (1-t)^(b-1), {t, 0, z}]` for `Re a, Re b > 0, |z| < 1`.
Wolfram primaries 06.19.02.0001.01 (integral), 06.19.02.0002.01
(hypergeometric form), 06.19.02.0003.01 (finite sum for `Beta[z, -n, m]`),
06.19.02.0004.01 (pole case `Beta[z, -n, b] == ComplexInfinity`). -/
opaque wolframIncompleteBeta : ℂ → ℂ → ℂ → ℂ

/-- Generalized incomplete beta function `B(z₁, z₂, a, b)`.
No Mathlib object; difference of `wolframIncompleteBeta` at the endpoints.
Wolfram primary 06.20.02.0001.01:
`Beta[z1, z2, a, b] == Integrate[t^(a-1) (1-t)^(b-1), {t, z1, z2}]`. -/
def wolframGenIncompleteBeta (z₁ z₂ a b : ℂ) : ℂ :=
  wolframIncompleteBeta z₂ a b - wolframIncompleteBeta z₁ a b

/-- Regularized incomplete beta function `I_z(a,b) = B(z,a,b)/B(a,b)`.
No Mathlib object; ratio of the incomplete and complete beta functions.
Wolfram primary 06.21.02.0001.01:
`BetaRegularized[z, a, b] == Beta[z, a, b] / Beta[a, b]`. -/
noncomputable def wolframBetaRegularized (z a b : ℂ) : ℂ :=
  wolframIncompleteBeta z a b / wolframBeta a b

/-- Generalized regularized incomplete beta function.
No Mathlib object.
Wolfram primary 06.22.02.0001.01:
`BetaRegularized[z1, z2, a, b] == (1/Beta[a, b]) Beta[z1, z2, a, b]`. -/
def wolframGenBetaRegularized' (z₁ z₂ a b : ℂ) : ℂ :=
  (wolframIncompleteBeta z₂ a b - wolframIncompleteBeta z₁ a b) / wolframBeta a b
def wolframGenBetaRegularized (z₁ z₂ a b : ℂ) : ℂ :=
  wolframGenIncompleteBeta z₁ z₂ a b / wolframBeta a b

/-- Inverse of the regularized incomplete beta function (in `z`).
No Mathlib object; specified implicitly by `BetaRegularized[w, a, b] = z`.
Wolfram primary 06.23.02.0001.01: `z == BetaRegularized[w, a, b]` with
`w == InverseBetaRegularized[z, a, b]`. -/
opaque wolframInverseBetaRegularized : ℂ → ℂ → ℂ → ℂ

/-- Inverse of the generalized regularized incomplete beta function.
No Mathlib object; specified implicitly by
`BetaRegularized[z₁, w, a, b] = z₂`.
Wolfram primary 06.24.02.0001.01. -/
opaque wolframInverseGenBetaRegularized : ℂ → ℂ → ℂ → ℂ → ℂ

/-- Error function, wrapper over `Complex'.erf` (Mathlib has no `erf`).
Defining series: `(2/Sqrt[Pi]) Sum[((-1)^k z^(2k+1))/(k! (2k+1)), {k, 0, Infinity}]`.
Wolfram primary 06.25.02.0001.01. -/
abbrev wolframErf : ℂ → ℂ := Complex'.erf

/-- Generalized error function `Erf[z₁, z₂] = Erf[z₂] - Erf[z₁]`.
Wolfram primary 06.26.02.0001.01. -/
def wolframErfGen (z₁ z₂ : ℂ) : ℂ := wolframErf z₂ - wolframErf z₁

/-- Complementary error function, wrapper over `Complex'.erfc`
(Mathlib has no `erfc`); `Erfc[z] = 1 - Erf[z]`.
Wolfram primary 06.27.02.0001.01. -/
abbrev wolframErfc : ℂ → ℂ := Complex'.erfc

/-- Imaginary error function, wrapper over `Complex'.erfi` (Mathlib has no `erfi`).
Defining series: `(2/Sqrt[Pi]) Sum[z^(2k+1)/(k! (2k+1)), {k, 0, Infinity}]`.
Wolfram primary 06.28.02.0001.01. -/
abbrev wolframErfi : ℂ → ℂ := Complex'.erfi

/-- Inverse error function. No Mathlib object; specified implicitly by `Erf[w] = z`.
Wolfram primary 06.29.02.0001.01: `z == Erf[w]` with `w == InverseErf[z]`. -/
opaque wolframInverseErf : ℂ → ℂ

/-- Inverse of the generalized error function. No Mathlib object; specified
implicitly by `Erf[z₁, w] = z₂`.
Wolfram primary 06.30.02.0001.01. -/
opaque wolframInverseErfGen : ℂ → ℂ → ℂ → ℂ

/-- Inverse complementary error function. No Mathlib object; specified
implicitly by `Erfc[w] = z`.
Wolfram primary 06.31.02.0001.01: `z == Erfc[w]` with `w == InverseErfc[z]`. -/
opaque wolframInverseErfc : ℂ → ℂ

/-- Fresnel integral S, wrapper over `Complex'.fresnelS` (Mathlib has no Fresnel
integrals); `FresnelS[z] == Integrate[Sin[(Pi t^2)/2], {t, 0, z}]`.
Wolfram primary 06.32.02.0001.01. -/
abbrev wolframFresnelS : ℂ → ℂ := Complex'.fresnelS

/-- Fresnel integral C, wrapper over `Complex'.fresnelC` (Mathlib has no Fresnel
integrals); `FresnelC[z] == Integrate[Cos[(Pi t^2)/2], {t, 0, z}]`.
Wolfram primary 06.33.02.0001.01. -/
abbrev wolframFresnelC : ℂ → ℂ := Complex'.fresnelC

/-- Exponential integral E. Mathlib has no `ExpIntegralE`; defined by
`ExpIntegralE[ν, z] == Integrate[1/(E^(z t) t^ν), {t, 1, Infinity}]`; series form:
`ExpIntegralE[ν, z] == z^(ν-1) Γ(1-ν, z)` for `ν ∉ ℤ_{≥1}` (recurrence
E(n, z) = (E^{-z} - n·E(n+1, z))/...); we define directly via
`z^(ν-1)·incompleteGamma(1-ν, z)` (equivalent to the integral).
Wolfram primary 06.34.02.0001.01. -/
noncomputable def wolframExpIntegralE (ν z : ℂ) : ℂ :=
  z ^ (ν - 1) * Complex'.incompleteGamma (1 - ν) z

/-- Exponential integral Ei. Mathlib has no `ExpIntegralEi`; defined by
`Sum[z^k/(k k!), {k, 1, Infinity}] + EulerGamma + (1/2)(Log[z] - Log[1/z])`.
Wolfram primary 06.35.02.0001.01, defined directly from the series. -/
noncomputable def wolframExpIntegralEi (z : ℂ) : ℂ :=
  (∑' k : ℕ, z ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℂ))) +
    ((Real.eulerMascheroniConstant : ℝ) : ℂ) +
    (1 / 2) * (Complex.log z - Complex.log (1 / z))

/-- Logarithmic integral. Mathlib has no `LogIntegral`; defined by
`LogIntegral[z] == Integrate[1/Log[t], {t, 0, z}] == ExpIntegralEi[Log[z]]`
(the logarithmic-integral chain). Defined via that chain.
Wolfram primary 06.36.02.0001.01. -/
noncomputable def wolframLogIntegral (z : ℂ) : ℂ :=
  wolframExpIntegralEi (Complex.log z)

/-- Sine integral. Mathlib has no `SinIntegral`; defined by
`SinIntegral[z] == Integrate[Sin[t]/t, {t, 0, z}]`; series form:
`Σ (-1)^k·z^(2k+1)/((2k+1)^(2k+1)!·(2k+1))` (progressive anti-derivative of
`Sin[t]/t`). Defined by that series.
Wolfram primary 06.37.02.0001.01. -/
noncomputable def wolframSinIntegral (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((-1 : ℂ) ^ k * z ^ (2 * (k : ℂ) + 1)) /
    ((((2 * (k : ℂ)) + 1)) * ((2 * k + 1).factorial : ℂ))

/-- Cosine integral. Mathlib has no `CosIntegral`; defined by
`CosIntegral[z] == Integrate[(Cos[t]-1)/t, {t, 0, z}] + Log[z] + EulerGamma`;
series form: `Σ (-1)^k·z^(2k)/((2k)·(2k)!·(2k)) + Log[z] + EulerGamma`.
Wolfram primary 06.38.02.0001.01. -/
noncomputable def wolframCosIntegral (z : ℂ) : ℂ :=
  (∑' k : ℕ, ((-1 : ℂ) ^ k * z ^ (2 * k)) /
      ((2 * (k : ℂ)) * ((2 * k).factorial : ℂ) * (2 * (k : ℂ)))) +
    ((Real.eulerMascheroniConstant : ℝ) : ℂ) + Complex.log z

/-- Hyperbolic sine integral. Mathlib has no `SinhIntegral`; defined by
`SinhIntegral[z] == Integrate[Sinh[t]/t, {t, 0, z}]`; series form:
`Σ z^(2k+1)/((2k+1)·(2k+1)!(2k+1))`.
Wolfram primary 06.39.02.0001.01. -/
noncomputable def wolframSinhIntegral (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ (2 * (k : ℂ) + 1) /
    (((2 * (k : ℂ)) + 1) * ((2 * k + 1).factorial : ℂ) * ((2 * (k : ℂ)) + 1))

/-- Hyperbolic cosine integral. Mathlib has no `CoshIntegral`; defined by
`CoshIntegral[z] == Integrate[(Cosh[t]-1)/t, {t, 0, z}] + Log[z] + EulerGamma`;
series form: `Σ z^(2k)/((2k)·(2k)·(2k)!) + Log[z] + EulerGamma`.
Wolfram primary 06.40.02.0001.01. -/
noncomputable def wolframCoshIntegral (z : ℂ) : ℂ :=
  (∑' k : ℕ, z ^ (2 * k) /
      ((2 * (k : ℂ)) * (2 * (k : ℂ)) * ((2 * k).factorial : ℂ))) +
    ((Real.eulerMascheroniConstant : ℝ) : ℂ) + Complex.log z

/-- Subfactorial (derangements). Mathlib's `Combinatorics/Derangements` has no
scalar `subfactorial` object, so this is opaque; the defining relation is
`Subfactorial[z] == Gamma[z + 1, -1]/E`.
Wolfram primary 06.42.02.0001.01. -/
noncomputable def wolframSubfactorial (z : ℂ) : ℂ :=
  Complex'.incompleteGamma (z + 1) (-1) / ((Real.exp 1 : ℝ) : ℂ)


/-- Elliptic integrals, complete and incomplete: `ellipticK` (08.02.02.0001),
  `ellipticE` (08.01.02.0001), `ellipticPi` (08.03.02.0001), `ellipticF`
  (08.05.02.0001), `ellipticEInc` (08.04.02.0001), `ellipticPiInc`
  (08.06.02.0001), Jacobi zeta
  (formula 08.07.02.0001):
  `JacobiZeta[z, m] == EllipticE[z, m] - (EllipticE[m]/EllipticK[m])·EllipticF[z, m]`.
  The incomplete integrals `ellipticF` / `ellipticEInc` / `ellipticPiInc` are
  true path integrals, not elementary functions, so they stay opaque; the
  complete ones are defined via primary definitions 08.01.02.0001–08.03.02.0001
  (`EllipticE[z] == EllipticE[π/2, z]`, `EllipticK[z] == EllipticF[π/2, z]`,
  `EllipticPi[n, m] == EllipticPi[n, π/2, m]`).
  The incomplete first-kind integral `ellipticF` itself is a true path
  integral (primary definition 08.05.02.0001.01:
  `Integrate[1/Sqrt[1 - m·Sin[t]²], {t, 0, z}]`), so it stays opaque, and
  the definitions below come after it. -/
opaque ellipticF : ℂ → ℂ → ℂ

/-- Incomplete elliptic integral of the second kind `EllipticE[z, m]`, a true
path integral (primary definition 08.04.02.0001.01):
`Integrate[Sqrt[1 - m·Sin[t]²], {t, 0, z}]`; kept opaque. -/
opaque ellipticEInc : ℂ → ℂ → ℂ

/-- Incomplete elliptic integral of the third kind `EllipticPi[n, z, m]`, a true
path integral (primary definition 08.06.02.0001.01):
`Integrate[1/((1 - n·Sin[t]²)·Sqrt[1 - m·Sin[t]²]), {t, 0, z}]`; kept opaque. -/
opaque ellipticPiInc : ℂ → ℂ → ℂ → ℂ

/-- Complete elliptic integral of the first kind, `EllipticK[m] == EllipticF[π/2, m]`
(primary definition 08.02.02.0001.01). -/
noncomputable def ellipticK (m : ℂ) : ℂ := ellipticF (((Real.pi : ℝ) : ℂ) / 2) m

/-- Complete elliptic integral of the second kind, `EllipticE[m] == EllipticE[π/2, m]`
(primary definition 08.01.02.0001.01) over the incomplete `ellipticEInc`. -/
noncomputable def ellipticE (m : ℂ) : ℂ := ellipticEInc (((Real.pi : ℝ) : ℂ) / 2) m

/-- Complete elliptic integral of the third kind, `EllipticPi[n, m] == EllipticPi[n, π/2, m]`
(primary definition 08.03.02.0001.01) over the incomplete `ellipticPiInc`. -/
noncomputable def ellipticPi (n m : ℂ) : ℂ :=
  ellipticPiInc n (((Real.pi : ℝ) : ℂ) / 2) m



/-- Jacobi zeta function (primary definition 08.07.02.0001.01):
`JacobiZeta[z, m] == EllipticE[z, m] - (EllipticE[m]/EllipticK[m])·EllipticF[z, m]`. -/
noncomputable def jacobiZeta (z m : ℂ) : ℂ :=
  ellipticEInc z m - (ellipticE m / ellipticK m) * ellipticF z m

/-- Jacobi elliptic theta functions (Na/EllipticTheta form), primary definitions
  09.01.02.0001–09.08.02.0001 (`q`-series over `k ≥ 1`, plus constant term
  `1` for `n = 0, 3, 4` and `2·q^(1/4)·Cos` etc.); kept opaque since the
  exact theta-constant normalisation is defined by the univariate series with
  the `Abs q < 1` domain constraint that Lean's `tsum` cannot discharge
  automatically here. -/
opaque ellipticTheta : ℕ → ℂ → ℂ → ℂ


opaque ellipticThetaPrime : ℕ → ℂ → ℂ → ℂ

/-- Elliptic nome `q = Exp[-π·EllipticK[1-m]/EllipticK[m]]`
(primary definition 09.53.02.0001.01). -/
noncomputable def ellipticNomeQ (m : ℂ) : ℂ :=
  Complex.exp (-(((Real.pi : ℝ) : ℂ) * ellipticK (1 - m)) / ellipticK m)

/-- Neville theta C (primary definition 09.09.02.0001.01):
`(√(2π)·q^(1/4))/(m^(1/4)·√K(m))·Σ q^(k(k+1))·Cos[(2k+1)π·z/(2K(m))]`. -/
noncomputable def nevilleThetaC (z m : ℂ) : ℂ :=
  (Complex.sqrt (2 * ((Real.pi : ℝ) : ℂ)) * ellipticNomeQ m ^ ((1 : ℂ) / 4) /
    (m ^ ((1 : ℂ) / 4) * Complex.sqrt (ellipticK m))) *
    (∑' k : ℕ, ellipticNomeQ m ^ ((k : ℂ) * ((k : ℂ) + 1)) *
      Complex.cos (((2 * (k : ℂ)) + 1) * ((Real.pi : ℝ) : ℂ) * z /
        (2 * ellipticK m)))

/-- Neville theta D (primary definition 09.10.02.0001.01):
`√(π/2)·(1/√K(m))·(1 + 2·Σ q^(k²)·Cos[k π·z/K(m)])`. -/
noncomputable def nevilleThetaD (z m : ℂ) : ℂ :=
  Complex.sqrt (((Real.pi : ℝ) : ℂ) / 2) * (1 / Complex.sqrt (ellipticK m)) *
    (1 + 2 * (∑' k : ℕ, ellipticNomeQ m ^ ((k : ℂ) ^ 2) *
      Complex.cos (((k : ℂ) * ((Real.pi : ℝ) : ℂ) * z) / ellipticK m)))

/-- Neville theta N (primary definition 09.11.02.0001.01):
`(√π/(√2·(1-m)^(1/4)·√K(m)))·(1 + 2·Σ (-1)^k·q^(k²)·Cos[k π·z/K(m)])`. -/
noncomputable def nevilleThetaN (z m : ℂ) : ℂ :=
  (Complex.sqrt ((Real.pi : ℝ) : ℂ) /
    (Complex.sqrt (2 : ℂ) * (1 - m) ^ ((1 : ℂ) / 4) * Complex.sqrt (ellipticK m))) *
    (1 + 2 * (∑' k : ℕ, ((-1 : ℂ) ^ k * ellipticNomeQ m ^ ((k : ℂ) ^ 2) *
      Complex.cos (((k : ℂ) * ((Real.pi : ℝ) : ℂ) * z) / ellipticK m))))

/-- Neville theta S (primary definition 09.12.02.0001.01):
`(√(2π)·q^(1/4))/((1-m)^(1/4)·m^(1/4)·√K(m))·Σ (-1)^k·q^(k(k+1))·
Sin[(2k+1)π·z/(2K(m))]`. -/
noncomputable def nevilleThetaS (z m : ℂ) : ℂ :=
  (Complex.sqrt (2 * ((Real.pi : ℝ) : ℂ)) * ellipticNomeQ m ^ ((1 : ℂ) / 4) /
    ((1 - m) ^ ((1 : ℂ) / 4) * m ^ ((1 : ℂ) / 4) * Complex.sqrt (ellipticK m))) *
    (∑' k : ℕ, ((-1 : ℂ) ^ k * ellipticNomeQ m ^ ((k : ℂ) * ((k : ℂ) + 1)) *
      Complex.sin (((2 * (k : ℂ)) + 1) * ((Real.pi : ℝ) : ℂ) * z /
        (2 * ellipticK m))))

/-- Weierstrass P (09.13.02.0001 lattice sum), PPrime (09.14.02.0001),
Sigma (09.15.02.0001 product), associated Sigma_n n in 1..3 (09.16.02.0001),
Zeta (09.17.02.0001). Invariants g2 g3 carried explicitly. Mathlib has only
lattice-parameterized PeriodPair.weierstrassP, no invariant-pair P/Sigma/Zeta;
all opaque. Carrier relations in 09.13.02.0002-0006, 09.14.02.0002-0006,
09.15.02.0002-0006, 09.16.02.0002-0006, 09.17.02.0002-0006 are recorded
in the docstrings of the half-period accessors below; the remaining carrier
relations are 09.13.02.0003-0006, 09.14.02.0003-0006, 09.15.02.0003-0006,
09.16.02.0003-0006, 09.17.02.0003-0006, 09.20.02.0003, 09.20.02.0007 and
09.21.02.0003-0006. -/
opaque weierstrassP : ℂ → ℂ → ℂ → ℂ


opaque weierstrassPPrime : ℂ → ℂ → ℂ → ℂ


opaque weierstrassSigma : ℂ → ℂ → ℂ → ℂ

/-- Weierstrass zeta function `WeierstrassZeta[z, {g2, g3}]` (09.17.02.0001), the invariants
carried explicitly. Opaque. -/
opaque weierstrassZeta : ℂ → ℂ → ℂ → ℂ


opaque weierstrassSigmaAssoc : ℕ → ℂ → ℂ → ℂ → ℂ

/-- Half-periods WeierstrassHalfPeriods g2 g3 = (w1, w3) (09.18.02.0001, pair form
09.18.02.0002); invariants WeierstrassInvariants w1 w3 = (g2, g3) (09.19.02.0001);
half-period set (w1, w2, w3) with w2 = -w1 - w3 (09.20.02.0002, 09.21.02.0002);
half-period values e_k = P(w_k) (09.20.02.0001, 09.20.02.0005, 09.21.02.0008, and
the e_n carrier lines 09.13.02.0004 etc); PPrime values at half periods
(09.20.02.0006, 09.20.02.0008, 09.21.02.0009, 09.21.02.0010); zeta values
eta_n = Zeta(w_n) (09.21.02.0001, 09.20.02.0009, and the eta_n carrier lines
09.13.02.0005 etc); nome q = Exp(Pi I w3 / w1) (09.13.02.0006 etc, 09.16.02.0006,
09.20.02.0010, 09.21.02.0007). All opaque. -/
opaque weierstrassHalfPeriods : ℂ → ℂ → ℂ × ℂ


opaque weierstrassInvariants : ℂ → ℂ → ℂ × ℂ


opaque weierstrassPHalfPeriodsSet : ℂ → ℂ → ℂ × ℂ × ℂ


opaque weierstrassPHalfPeriodValues : ℂ → ℂ → ℂ × ℂ × ℂ


opaque weierstrassPPrimeHalfPeriodValues : ℂ → ℂ → ℂ × ℂ × ℂ


opaque weierstrassZetaHalfPeriodValues : ℂ → ℂ → ℂ × ℂ × ℂ


opaque weierstrassNome : ℂ → ℂ → ℂ

/-- Inverse WeierstrassP (09.22.02.0001 inverse relation, 09.22.02.0002 integral form)
and pair version on curve points (09.23.02.0001, 09.23.02.0002). Opaque. -/
opaque inverseWeierstrassP : ℂ → ℂ → ℂ → ℂ


opaque inverseWeierstrassPPair : ℂ × ℂ → ℂ → ℂ → ℂ

/-- Jacobi amplitude am, inverse of ellipticF (09.24.02.0001). Opaque. -/
opaque jacobiAmplitude : ℂ → ℂ → ℂ

/-- Jacobi elliptic functions, each by its primary definition:
  `jacobiCD` = CN/DN (09.25.02.0001), `jacobiCN` = Cos(am) (09.26.02.0001),
  `jacobiCS` = CN/SN (09.27.02.0001), `jacobiDC` = DN/CN (09.28.02.0001),
  `jacobiDN` = d(am)/dz (09.29.02.0001), `jacobiDS` = DN/SN (09.30.02.0001),
  `jacobiNC` = 1/CN (09.31.02.0001), `jacobiND` = 1/DN (09.32.02.0001),
  `jacobiNS` = 1/SN (09.33.02.0001), `jacobiSC` = SN/CN (09.34.02.0001),
  `jacobiSD` = SN/DN (09.35.02.0001); `jacobiSN` = Sin(am) (09.36.02.0001),
  `jacobiCN` = Cos(am) (09.26.02.0001) and `jacobiDN` = d(am)/dz (09.29.02.0001).
  No Jacobi elliptic functions in Mathlib. The primary definitions are all
  arithmetic combinations of the base trio (SN, CN, DN), each of which needs
  the amplitude (09.26/09.29/09.36.02.0001), so the trio is opaque and the rest
  are defined from their primary definitions. -/
opaque jacobiSN : ℂ → ℂ → ℂ


opaque jacobiCN : ℂ → ℂ → ℂ


opaque jacobiDN : ℂ → ℂ → ℂ

/-- JacobiCD: primary definition 09.25.02.0001.01:
`JacobiCD[z, m] == JacobiCN[z, m]/JacobiDN[z, m]`. -/
noncomputable def jacobiCD (z m : ℂ) : ℂ := jacobiCN z m / jacobiDN z m

/-- JacobiCS: primary definition 09.27.02.0001.01:
`JacobiCS[z, m] == JacobiCN[z, m]/JacobiSN[z, m]`. -/
noncomputable def jacobiCS (z m : ℂ) : ℂ := jacobiCN z m / jacobiSN z m

/-- JacobiDC: primary definition 09.28.02.0001.01:
`JacobiDC[z, m] == JacobiDN[z, m]/JacobiCN[z, m]`. -/
noncomputable def jacobiDC (z m : ℂ) : ℂ := jacobiDN z m / jacobiCN z m

/-- JacobiDS: primary definition 09.30.02.0001.01:
`JacobiDS[z, m] == JacobiDN[z, m]/JacobiSN[z, m]`. -/
noncomputable def jacobiDS (z m : ℂ) : ℂ := jacobiDN z m / jacobiSN z m

/-- JacobiNC: primary definition 09.31.02.0001.01:
`JacobiNC[z, m] == 1/JacobiCN[z, m]`. -/
noncomputable def jacobiNC (z m : ℂ) : ℂ := 1 / jacobiCN z m

/-- JacobiND: primary definition 09.32.02.0001.01:
`JacobiND[z, m] == 1/JacobiDN[z, m]`. -/
noncomputable def jacobiND (z m : ℂ) : ℂ := 1 / jacobiDN z m

/-- JacobiNS: primary definition 09.33.02.0001.01:
`JacobiNS[z, m] == 1/JacobiSN[z, m]`. -/
noncomputable def jacobiNS (z m : ℂ) : ℂ := 1 / jacobiSN z m

/-- JacobiSC: primary definition 09.34.02.0001.01:
`JacobiSC[z, m] == JacobiSN[z, m]/JacobiCN[z, m]`. -/
noncomputable def jacobiSC (z m : ℂ) : ℂ := jacobiSN z m / jacobiCN z m

/-- JacobiSD: primary definition 09.35.02.0001.01:
`JacobiSD[z, m] == JacobiSN[z, m]/JacobiDN[z, m]`. -/
noncomputable def jacobiSD (z m : ℂ) : ℂ := jacobiSN z m / jacobiDN z m

/-- Inverse Jacobi functions, each by inverse relation plus integral form:
CD (09.37.02.0001, 09.37.02.0002), CN (09.38.02.0001, 09.38.02.0002),
CS (09.39.02.0001, 09.39.02.0002), DC (09.40.02.0001, 09.40.02.0002),
DN (09.41.02.0001, 09.41.02.0002), DS (09.42.02.0001, 09.42.02.0002),
NC (09.43.02.0001, 09.43.02.0002), ND (09.44.02.0001, 09.44.02.0002),
NS (09.45.02.0001, 09.45.02.0002), SC (09.46.02.0001, 09.46.02.0002),
SD (09.47.02.0001, 09.47.02.0002), SN (09.48.02.0001, 09.48.02.0002).
No InverseJacobi in Mathlib; all opaque. -/
opaque inverseJacobiCD : ℂ → ℂ → ℂ


opaque inverseJacobiCN : ℂ → ℂ → ℂ


opaque inverseJacobiCS : ℂ → ℂ → ℂ


opaque inverseJacobiDC : ℂ → ℂ → ℂ


opaque inverseJacobiDN : ℂ → ℂ → ℂ


opaque inverseJacobiDS : ℂ → ℂ → ℂ


opaque inverseJacobiNC : ℂ → ℂ → ℂ


opaque inverseJacobiND : ℂ → ℂ → ℂ


opaque inverseJacobiNS : ℂ → ℂ → ℂ


opaque inverseJacobiSC : ℂ → ℂ → ℂ


opaque inverseJacobiSD : ℂ → ℂ → ℂ


opaque inverseJacobiSN : ℂ → ℂ → ℂ

/-- Dedekind eta (primary definition 09.49.02.0001.01, `Im z > 0`):
`E^(π·I·z/12)·Π (1 - E^(2π·I·k·z))` over `k ≥ 1`. -/
noncomputable def dedekindEta (z : ℂ) : ℂ :=
  Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I * z / 12) *
    (∏' k : ℕ, (1 - Complex.exp (2 * ((Real.pi : ℝ) : ℂ) * Complex.I * ((k + 1 : ℕ) : ℂ) * z)))

/-- Klein invariant J (primary definition 09.50.02.0001.01, `Im z > 0`):
`((θ₂(0,q)⁸ + θ₃(0,q)⁸ + θ₄(0,q)⁸)³)/(54·(θ₂(0,q)·θ₃(0,q)·θ₄(0,q))⁸)` with
`q = E^(π I z)`; the theta-constant `ellipticTheta` stays opaque, so J is
kept opaque here (its normalisation is fixed by the primary definition). -/
opaque kleinInvariantJ : ℂ → ℂ

/-- Modular lambda (primary definition 09.51.02.0001.01, `Im z > 0`):
`16·E^(π I z)·Π ((1 + E^(2k π I z))/(1 + E^((2k-1) π I z)))⁸` over `k ≥ 1`. -/
noncomputable def modularLambda (z : ℂ) : ℂ :=
  16 * Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I * z) *
    (∏' k : ℕ, (
      (((1 + Complex.exp (2 * ((k + 1 : ℕ) : ℂ) * ((Real.pi : ℝ) : ℂ) * Complex.I * z)) /
        (1 + Complex.exp (((2 * ((k : ℕ) + 1) : ℂ)) * ((Real.pi : ℝ) : ℂ) * Complex.I * z))) ^ 8)))

/-- Inverse elliptic nome (primary definition 09.52.02.0001.01, `|z| < 1`):
`16·z·Π ((1 + z^(2k))/(1 + z^(2k-1)))⁸` over `k ≥ 1`. -/
noncomputable def inverseEllipticNomeQ (z : ℂ) : ℂ :=
  16 * z * (∏' k : ℕ, (
    (((1 + z ^ (2 * ((k + 1 : ℕ) : ℂ))) /
      (1 + z ^ (2 * ((k : ℕ) + 1) - 1))) ^ 8)))

/-- EllipticExp inverse of EllipticLog (09.55.02.0001), its derivative (09.56.02.0001),
EllipticLog integral form (09.57.02.0001). Opaque. -/
opaque ellipticExp : ℂ → ℂ → ℂ → ℂ × ℂ


opaque ellipticExpPrime : ℂ → ℂ → ℂ → ℂ × ℂ


opaque ellipticLog : ℂ × ℂ → ℂ → ℂ → ℂ

/-- Siegel theta, plain (09.58.02.0001) and with characteristics (09.59.02.0001).
Opaque. -/
opaque siegelTheta : List (List ℂ) → List ℂ → ℂ


opaque siegelThetaChar : List (List ℂ) → List (List ℂ) → List ℂ → ℂ

/-- Riemann zeta Dirichlet series for Re s > 1 (10.01.02.0001). Mathlib HAS
root-namespace riemannZeta; abbrev to it. -/
noncomputable abbrev zeta : ℂ → ℂ := riemannZeta

/-- Hurwitz Zeta s a (10.02.02.0001, 10.02.02.0002, 10.02.02.0006, 10.02.02.0007,
10.02.02.0008), classical (10.02.02.0003) and regularized classical (10.02.02.0004,
10.02.02.0005). Mathlib HurwitzZeta.hurwitzZeta takes a UnitAddCircle argument,
not a general complex shift; opaque. -/
opaque hurwitzZeta : ℂ → ℂ → ℂ


/-- Classical Hurwitz zeta (primary definition 10.02.02.0003.01, `Re s > 1`):
`ZetaClassical[s, a] == Σ 1/(a+k)^s` over `k ≥ 0`. -/
noncomputable def zetaClassical (s a : ℂ) : ℂ :=
  ∑' k : ℕ, 1 / (a + (k : ℂ)) ^ s

/-- Regularized classical Hurwitz zeta: `ZetaClassicalRegularized[s, a] ==
ZetaClassical[s, a]` (primary definition 10.02.02.0004/0005 reduce to the same
Dirichlet series away from poles). -/
noncomputable def zetaClassicalRegularized (s a : ℂ) : ℂ :=
  zetaClassical s a

/-- Generalized harmonic numbers of order `r`, complex extension.
No Mathlib object; for `r = 1` this is `wolframHarmonic z`, otherwise
`Zeta[r] - ZetaClassical[r, z + 1]` (zeta functions are chapter 10).
Wolfram primaries 06.17.02.0001.01 (`r ≠ 1`, via zeta:
`HarmonicNumber[z, r] == Zeta[r] - ZetaClassical[r, z+1]`),
06.17.02.0002.01 (integer case `Sum[1/k^r, {k, 1, n}]`),
06.17.02.0003.01 (`HarmonicNumber[z, 1] == EulerGamma + PolyGamma[1 + z]`).
Defined directly from the primary definitions. -/
noncomputable def wolframHarmonicGen (z r : ℂ) : ℂ :=
  if r = 1 then wolframHarmonic z else riemannZeta r - zetaClassical r (z + 1)

/-- Riemann-Siegel theta (primary definition 10.03.02.0001.01):
`-(Log[π]/2)·z - (I/2)·(LogGamma[1/4 + I·z/2] - LogGamma[1/4 - I·z/2])`. -/
noncomputable def riemannSiegelTheta (z : ℂ) : ℂ :=
  -Complex.log ((Real.pi : ℝ) : ℂ) / 2 * z -
    (Complex.I / 2) * (wolframLogGamma (1 / 4 + Complex.I * z / 2) -
      wolframLogGamma (1 / 4 - Complex.I * z / 2))

/-- Riemann-Siegel Z (primary definition 10.04.02.0001.01):
`E^(I·RiemannSiegelTheta[z])·Zeta[I·z + 1/2]`. -/
noncomputable def riemannSiegelZ (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * riemannSiegelTheta z) * zeta (Complex.I * z + 1 / 2)

/-- StieltjesGamma n, n in Integers, n >= 0 (10.05.02.0001). Mathlib has only the
unrelated StieltjesFunction; opaque. -/
opaque stieltjesGamma : ℕ → ℂ

/-- Lerch transcendent (primary definition 10.06.02.0001.01, `|z| < 1` or
`|z| = 1 ∧ Re s > 1`): `LerchPhi[z, s, a] == Σ z^k/((a+k)^2)^(s/2)`. -/
noncomputable def lerchPhi (z s a : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / ((a + (k : ℂ)) ^ 2) ^ (s / 2)

/-- Classical Lerch transcendent (primary definition 10.06.02.0003.01):
`LerchPhiClassical[z, s, a] == Σ z^k/(a+k)^s`. -/
noncomputable def lerchPhiClassical (z s a : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ k / (a + (k : ℂ)) ^ s

/-- Regularized classical Lerch transcendent (primary definition 10.06.02.0004.01);
same Dirichlet series as the classical form away from poles. -/
noncomputable def lerchPhiClassicalRegularized (z s a : ℂ) : ℂ :=
  lerchPhiClassical z s a

/-- Dilogarithm (primary definition 10.07.02.0001.01, `|z| < 1`):
`PolyLog[2, z] == Σ z^k/k²`. -/
noncomputable def dilog (z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ (k + 1) / (((k + 1 : ℕ) : ℂ) ^ 2)

/-- Polylogarithm (primary definition 10.08.02.0001.01, `|z| < 1`):
`PolyLog[ν, z] == Σ z^k/k^ν`. -/
noncomputable def polyLog (ν z : ℂ) : ℂ :=
  ∑' k : ℕ, z ^ (k + 1) / (((k + 1 : ℕ) : ℂ) ^ ν)

/-- Nielsen generalized polylogarithm (primary definition 10.09.02.0001.01,
`|z| < 1`, `p ∈ ℤ, p > 0`, `p : ℕ`):
`PolyLog[ν, p, z] == Σ (-1)^(k+p)·StirlingS1[k, p]·z^k/(k^ν·k!)`. -/
noncomputable def nielsenPolyLog (ν : ℂ) (p : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((-1 : ℂ) ^ ((k + 1 + p) : ℂ) *
    (if k = 0 then 0 else (Int'.stirlingS1 (k + 1) p : ℂ)) * z ^ (k + 1)) /
    (((k + 1 : ℕ) : ℂ) ^ ν * ((k + 1).factorial : ℂ))

/-- RamanujanTau L-series (primary definition 10.10.02.0001.01, `Re z > 6`):
`RamanujanTauL[z] == Σ RamanujanTau[n]/n^z` over `n ≥ 1`, with `Nat'.ramanujanTau`
the arithmetic function of `WolframFuncs/Int.lean`. -/
noncomputable def ramanujanTauL (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((Int'.ramanujanTau (n + 1) : ℤ) : ℂ) / (((n + 1 : ℕ) : ℂ) ^ z)

/-- RamanujanTau Z (primary definition 10.11.02.0001.01):
`RamanujanTauZ[z] == (2^(-I·z)·π^(-1/2 - I·z)·RamanujanTauL[6 + I·z]·Γ(6 + I·z)·
Sqrt[Sinh[π·z]/(z·(1+z²)·(4+z²)·(9+z²)·(16+z²)·(25+z²))])`. -/
noncomputable def ramanujanTauZ (z : ℂ) : ℂ :=
  (2 : ℂ) ^ (-Complex.I * z) * ((Real.pi : ℝ) : ℂ) ^ (-1 / 2 - Complex.I * z) *
    ramanujanTauL (6 + Complex.I * z) * Complex.Gamma (6 + Complex.I * z) *
    Complex.sqrt (Complex.sinh (((Real.pi : ℝ) : ℂ) * z) /
      (z * (1 + z ^ 2) * (4 + z ^ 2) * (9 + z ^ 2) * (16 + z ^ 2) * (25 + z ^ 2)))

/-- RamanujanTau theta (primary definition 10.12.02.0001.01):
`RamanujanTauTheta[z] == -Log[2π]·z - (I/2)·(LogGamma[6 + I·z] - LogGamma[6 - I·z])`. -/
noncomputable def ramanujanTauTheta (z : ℂ) : ℂ :=
  -Complex.log (2 * ((Real.pi : ℝ) : ℂ)) * z -
    (Complex.I / 2) * (wolframLogGamma (6 + Complex.I * z) -
      wolframLogGamma (6 - Complex.I * z))

/-- The `k`-th nontrivial zero of `Zeta`, specified implicitly by
`Zeta[y] == 0 /; y == ZetaZero[k]` (primary definition 10.13.02.0001.01) with
`ZetaZero[-k] == 1 - ZetaZero[k]` (10.13.02.0002.01); there is no zero-*finding*
object in Mathlib, so this stays opaque. -/
opaque zetaZero : ℤ → ℂ

/-- Even/odd Mathieu C, S (11.01.02.0001, 11.02.02.0001, bare heads), primes
(11.03.02.0001, 11.04.02.0001), characteristic values A, B (11.05.02.0001,
11.06.02.0001, bare heads), characteristic exponent (11.07.02.0001, bare head).
No Mathieu in Mathlib (only an author name); all opaque. -/
opaque mathieuC : ℂ → ℂ → ℂ → ℂ


opaque mathieuS : ℂ → ℂ → ℂ → ℂ


opaque mathieuCPrime : ℂ → ℂ → ℂ → ℂ


opaque mathieuSPrime : ℂ → ℂ → ℂ → ℂ


opaque mathieuCharacteristicA : ℂ → ℂ → ℂ


opaque mathieuCharacteristicB : ℂ → ℂ → ℂ


opaque mathieuCharacteristicExponent : ℂ → ℂ → ℂ

/-- Spheroidal wave functions. Bare-head primary definitions: angular
  `spheroidalPS` (11.08.02.0001), `spheroidalQS` (11.09.02.0001), radial
  `spheroidalS1` (11.10.02.0001) and `spheroidalS2` (11.11.02.0001); derivatives
  `spheroidalPSPrime` (11.12.02.0001), `spheroidalQSPrime` (11.13.02.0001),
  `spheroidalS1Prime` (11.14.02.0001) and `spheroidalS2Prime` (11.15.02.0001);
  eigenvalue (11.16.02.0001), joining factor (11.17.02.0001) and radial factor
  (11.18.02.0001). No Spheroidal functions in Mathlib; all opaque. -/
opaque spheroidalPS : ℂ → ℂ → ℂ → ℂ → ℂ


opaque spheroidalQS : ℂ → ℂ → ℂ → ℂ → ℂ


opaque spheroidalS1 : ℂ → ℂ → ℂ → ℂ → ℂ


opaque spheroidalS2 : ℂ → ℂ → ℂ → ℂ → ℂ


opaque spheroidalPSPrime : ℂ → ℂ → ℂ → ℂ → ℂ


opaque spheroidalQSPrime : ℂ → ℂ → ℂ → ℂ → ℂ


opaque spheroidalS1Prime : ℂ → ℂ → ℂ → ℂ → ℂ


opaque spheroidalS2Prime : ℂ → ℂ → ℂ → ℂ → ℂ


opaque spheroidalEigenvalue : ℂ → ℂ → ℂ → ℂ


opaque spheroidalJoiningFactor : ℂ → ℂ → ℂ → ℂ



opaque spheroidalRadialFactor : ℂ → ℂ → ℂ → ℂ


/-- `log (exp w)` for arbitrary complex `w`: the principal value plus the
integer `2π`-shift, written Wolfram-style as
`w + 2 π ⌊(π − Im w) / (2π)⌋ · I`.  This is the unconditional Floor-form of
Mathlib's conditional `Complex.log_exp`; the shift `k` is exactly the integer
with `−π < Im (w + 2πk·I) ≤ π` (`Complex.log_exp` applies to that argument). -/
theorem log_exp_floor (w : ℂ) :
    Complex.log (Complex.exp w)
      = w + ((2 : ℂ) * ((Real.pi : ℝ) : ℂ)
          * ((Int.floor ((Real.pi - w.im) / ((2 : ℝ) * Real.pi)) : ℤ) : ℂ)) * Complex.I := by
  set k := Int.floor ((Real.pi - w.im) / ((2 : ℝ) * Real.pi)) with hk
  have hpos : (0 : ℝ) < (2 : ℝ) * Real.pi := Real.two_pi_pos
  have d1 : ((Real.pi - w.im) / ((2 : ℝ) * Real.pi)) * ((2 : ℝ) * Real.pi)
      = Real.pi - w.im :=
    div_mul_cancel₀ (Real.pi - w.im) (ne_of_gt hpos)
  have hk₁ : (k : ℝ) ≤ (Real.pi - w.im) / ((2 : ℝ) * Real.pi) := by
    rw [hk]
    exact (Int.le_floor).1 (le_refl _)
  have hk₂ : (Real.pi - w.im) / ((2 : ℝ) * Real.pi) < (k : ℝ) + 1 := by
    rw [hk]
    exact Int.lt_floor_add_one _
  have hmul₁ : (k : ℝ) * ((2 : ℝ) * Real.pi)
      ≤ ((Real.pi - w.im) / ((2 : ℝ) * Real.pi)) * ((2 : ℝ) * Real.pi) :=
    mul_le_mul_of_nonneg_right hk₁ (le_of_lt hpos)
  have e1 : (k : ℝ) * ((2 : ℝ) * Real.pi) ≤ Real.pi - w.im := by
    rw [d1] at hmul₁
    exact hmul₁
  have e2 : Real.pi - w.im < (k : ℝ) * ((2 : ℝ) * Real.pi) + ((2 : ℝ) * Real.pi) := by
    have h := mul_lt_mul_of_pos_right hk₂ Real.two_pi_pos
    rw [add_mul, one_mul, d1] at h
    exact h
  have himLo : -(Real.pi) < w.im + ((2 : ℝ) * Real.pi) * (k : ℝ) := by
    have h1 : (k : ℝ) * ((2 : ℝ) * Real.pi) = ((2 : ℝ) * Real.pi) * (k : ℝ) := by ring
    linarith
  have himHi : w.im + ((2 : ℝ) * Real.pi) * (k : ℝ) ≤ Real.pi := by
    have h1 : (k : ℝ) * ((2 : ℝ) * Real.pi) = ((2 : ℝ) * Real.pi) * (k : ℝ) := by ring
    linarith
  have hcast : ((2 : ℂ) * ((Real.pi : ℝ) : ℂ) * ((k : ℤ) : ℂ))
      = Complex.ofReal ((2 : ℝ) * Real.pi * (k : ℝ)) := by
    push_cast
    ring
  have hx₁ : -(Real.pi)
      < (w + ((2 : ℂ) * ((Real.pi : ℝ) : ℂ) * ((k : ℤ) : ℂ)) * Complex.I).im := by
    rw [hcast]
    have hr : (Complex.ofReal ((2 : ℝ) * Real.pi * (k : ℝ))).re
        = (2 : ℝ) * Real.pi * (k : ℝ) := Complex.ofReal_re _
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    rw [hr, mul_one, mul_zero, add_zero]
    exact himLo
  have hx₂ : (w + ((2 : ℂ) * ((Real.pi : ℝ) : ℂ) * ((k : ℤ) : ℂ)) * Complex.I).im ≤ Real.pi := by
    rw [hcast]
    have hr : (Complex.ofReal ((2 : ℝ) * Real.pi * (k : ℝ))).re
        = (2 : ℝ) * Real.pi * (k : ℝ) := Complex.ofReal_re _
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
    rw [hr, mul_one, mul_zero, add_zero]
    exact himHi
  have hex : Complex.exp (w + ((2 : ℂ) * ((Real.pi : ℝ) : ℂ) * ((k : ℤ) : ℂ)) * Complex.I)
      = Complex.exp w := by
    rw [Complex.exp_add]
    rw [show ((2 : ℂ) * ((Real.pi : ℝ) : ℂ) * ((k : ℤ) : ℂ)) * Complex.I
        = ((k : ℤ) : ℂ) * (2 * (((Real.pi : ℝ) : ℂ)) * Complex.I)
        by rw [hcast]; push_cast; ring]
    rw [Complex.exp_int_mul_two_pi_mul_I]
    ring
  have h1 : Complex.log (Complex.exp
        (w + ((2 : ℂ) * ((Real.pi : ℝ) : ℂ) * ((k : ℤ) : ℂ)) * Complex.I))
      = w + ((2 : ℂ) * ((Real.pi : ℝ) : ℂ) * ((k : ℤ) : ℂ)) * Complex.I :=
    Complex.log_exp hx₁ hx₂
  have h2 := congrArg Complex.log hex
  exact h2.symm.trans h1

end Complex'
