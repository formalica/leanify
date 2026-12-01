module
public import GenExpr.Frontend.Wolfram.Translate
public meta import GenExpr.Frontend.Wolfram.Translate

/-!
Tests of the Wolfram frontend: `InputForm` parsing into full form, and translation into Lean
propositions. Every `#guard` is checked when the module is built. Whether the translations
elaborate is checked by `lake exe wolfram2lean --check`.
-/

namespace GenExprTests.WolframTests
open GenExpr.Wolfram

private def full (s : String) : String :=
  match parse s with
  | .ok e => toString e
  | .error e => "error: " ++ e

private def stmt (s : String) : String :=
  match translate "t" s with
  | .ok t => t.typed.render {}
  | .error e => "error: " ++ e

/-! ## Parsing -/

-- Juxtaposition is multiplication, `/` binds tighter than juxtaposition to its left, unary minus
-- is looser than `^`.
#guard full "a/b c - -x^2 y" == "Subtract[Times[Divide[a, b], c], Times[Minus[Power[x, 2]], y]]"
-- `^` is right associative and takes a signed exponent; postfix `!` binds tighter than `^`.
#guard full "q^k^2 z^-1" == "Times[Power[q, Power[k, 2]], Power[z, Minus[1]]]"
#guard full "n!^2 + (2n)!!" == "Plus[Power[Factorial[n], 2], Factorial2[Times[2, n]]]"
-- Comparisons, chained or not, are `Inequality`; `&&` binds tighter than `||`.
#guard full "-1 < z < 0 || Element[z, Reals] && z > 1" ==
  "Or[Inequality[Minus[1], Less, z, Less, 0], And[Element[z, Reals], Inequality[z, Greater, 1]]]"
#guard full "f[x] /; f[x] == Sin[x]" ==
  "Condition[f[x], Inequality[f[x], Equal, Sin[x]]]"
-- Named characters: Greek letters are identifiers, `\[Pi]` is the constant.
#guard full "\\[Nu] + Subscript[\\[Alpha], 0] + \\[Pi]" == "Plus[ν, Subscript[α, 0], Pi]"
#guard full "Root[1 - #1^4 & , 6]" == "Root[Function[Subtract[1, Power[Slot[1], 4]]], 6]"
#guard full "Derivative[2][g][x]" == "Derivative[2][g][x]"
#guard full "Sin[x" == "error: expected ',' or ']' at 5, found ''"

/-! ## Translation -/

-- Variables are complex unless something narrows them.
#guard stmt "Sqrt[z] == z^(1/2)" == "∀ (z : ℂ), Complex.sqrt z = z ^ (1 / 2 : ℂ)"
#guard stmt "Gamma[z] Gamma[1 - z] == Pi/Sin[Pi z]" ==
  "∀ (z : ℂ), Complex.Gamma z * Complex.Gamma (1 - z) = (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)"
#guard stmt "Hypergeometric2F1[1/2, 1, 3/2, -z^2] == ArcTan[z]/z" ==
  "∀ (z : ℂ), Complex'.hypergeometric2F1 (1 / 2 : ℂ) 1 (3 / 2 : ℂ) (-z ^ 2) = Complex.arctan z / z"
-- A sum over the naturals, with the index cast where it meets complex numbers.
#guard stmt "Sum[z^k/k!, {k, 0, Infinity}] == E^z" ==
  "∀ (z : ℂ), (∑' k : ℕ, z ^ k / (Nat.factorial k : ℂ)) = Complex.exp z"
-- An unbounded sum starting above zero is reindexed from zero.
#guard stmt "Sum[1/k^s, {k, 1, Infinity}] == Zeta[s]" ==
  "∀ (s : ℂ), (∑' k : ℕ, 1 / (k + 1 : ℂ) ^ s) = riemannZeta s"
-- `Element[n, Integers] && n >= 0` declares `n : ℕ` and the bound disappears; `n > 0` stays.
#guard stmt "Gamma[n + 1] == n! /; Element[n, Integers] && n >= 0" ==
  "∀ (n : ℕ), Real.Gamma ((n : ℝ) + 1) = (Nat.factorial n : ℝ)"
#guard stmt "Sum[Sec[(2 k Pi)/n + z]^2, {k, 0, n - 1}] == n^2 Csc[n z]^2 /; Element[n, Integers] && n > 0" ==
  "∀ (n : ℕ) (z : ℂ), n > 0 → (∑ k ∈ Finset.range n, Complex'.sec (2 * (k : ℂ) * (Real.pi : ℂ) / (n : ℂ) + z) ^ 2) = (n : ℂ) ^ 2 * Complex'.csc ((n : ℂ) * z) ^ 2"
-- A variable used as a summation bound is an integer; the natural index stops at `toNat`.
#guard stmt "Sum[Binomial[n, k], {k, 0, n}] == 2^n" ==
  "∀ (n : ℤ), (∑ k ∈ Finset.range (n + 1).toNat, Complex'.binomial (n : ℂ) (k : ℂ)) = (2 : ℂ) ^ n"
-- Only `Nat.fib` exists at `ℕ`, but `Fibonacci[ν]` extends to `ℂ`, which is more general.
#guard stmt "Fibonacci[n + 1] == Fibonacci[n] + Fibonacci[n - 1]" ==
  "∀ (n : ℂ), Complex'.fibonacciFun (n + 1) 1 = Complex'.fibonacciFun n 1 + Complex'.fibonacciFun (n - 1) 1"
#guard stmt "PartitionsQ[17] == 38" == "Nat'.partitionsQ 17 = 38"
-- `Element[x, Reals]` declares `x : ℝ`; real functions are used where they agree with Wolfram.
#guard stmt "Sin[x]^2 + Cos[x]^2 == 1 /; Element[x, Reals]" ==
  "∀ (x : ℝ), Real.sin x ^ 2 + Real.cos x ^ 2 = 1"
-- Inside a disjunction `Element` is a proposition; complex comparisons use `ComplexOrder`.
#guard stmt "Log[z] == 2 ArcTanh[(z - 1)/(z + 1)] /; Im[z] < 0 || (Element[z, Reals] && z > 1)" ==
  "∀ (z : ℂ), z.im < 0 ∨ (z.im = 0 ∧ z > 1) → Complex.log z = 2 * Complex'.arctanh ((z - 1) / (z + 1))"
#guard stmt "Arg[-z] == Arg[z] - Pi /; !IntervalMemberQ[Interval[{-Infinity, 0}], z] && Im[z] > 0" ==
  "∀ (z : ℂ), ¬z ≤ 0 → z.im > 0 → Complex.arg (-z) = Complex.arg z - Real.pi"
#guard stmt "BesselJ[n, z] == (-1)^n BesselJ[-n, z] /; Element[n, Integers]" ==
  "∀ (n : ℤ) (z : ℂ), Complex'.besselJ (n : ℂ) z = (-1 : ℂ) ^ n * Complex'.besselJ (-(n : ℂ)) z"
#guard stmt "x == 1 /; !Element[x, Integers]" == "∀ (x : ℂ), ¬(∃ k' : ℤ, x = k') → x = 1"
-- Lists are multisets for `HypergeometricPFQ` and lists for `MeijerG`.
#guard stmt "HypergeometricPFQ[{a, b}, {c}, z] == Hypergeometric2F1[a, b, c, z]" ==
  "∀ (a b c z : ℂ), Complex'.hypergeometricPFQ {a, b} {c} z = Complex'.hypergeometric2F1 a b c z"
#guard stmt "MeijerG[{{}, {}}, {{0}, {}}, z] == Exp[-z]" ==
  "∀ (z : ℂ), Complex'.meijerG [] [] [0] [] z = Complex.exp (-z)"
-- Derivatives and antiderivatives come with an analyticity hypothesis.
#guard stmt "D[Sin[z], z] == Cos[z]" ==
  "∀ (z : ℂ), AnalyticAt ℂ (fun z => Complex.sin z) z → deriv (fun z => Complex.sin z) z = Complex.cos z"
#guard stmt "D[z^m, {z, n}] == Pochhammer[m - n + 1, n] z^(m - n)" ==
  "∀ (n : ℕ) (z m : ℂ), AnalyticAt ℂ (fun z => z ^ m) z → iteratedDeriv n (fun z => z ^ m) z = (ascPochhammer ℂ n).eval (m - (n : ℂ) + 1) * z ^ (m - (n : ℂ))"
#guard stmt "Integrate[Cos[a z], z] == Sin[a z]/a" ==
  "∀ (a z : ℂ), AnalyticAt ℂ (fun z => Complex.sin (a * z) / a) z → deriv (fun z => Complex.sin (a * z) / a) z = Complex.cos (a * z)"
-- A Wronskian is expanded; a real derivative variable is annotated in the `fun`.
#guard stmt "Wronskian[Cos[z], Sin[z], z] == 1" ==
  "∀ (z : ℂ), AnalyticAt ℂ (fun z => Complex.sin z) z → AnalyticAt ℂ (fun z => Complex.cos z) z → Complex.cos z * deriv (fun z => Complex.sin z) z - Complex.sin z * deriv (fun z => Complex.cos z) z = 1"
#guard stmt "Integrate[UnitStep[x], x] == x UnitStep[x]" ==
  "∀ (x : ℝ), AnalyticAt ℝ (fun (x : ℝ) => x * Real'.unitStep x) x → deriv (fun (x : ℝ) => x * Real'.unitStep x) x = Real'.unitStep x"
-- Definite integrals over real bounds.
#guard stmt "Integrate[E^(-t), {t, 0, Infinity}] == 1" ==
  "(∫ t in Set.Ioi (0 : ℝ), Real.exp (-t)) = 1"
-- A condition `w[z] == …` defines `w`.
#guard stmt "D[w[z], z] == w[z] /; w[z] == Exp[z]" ==
  "∀ (z : ℂ), AnalyticAt ℂ (fun z => Complex.exp z) z → deriv (fun z => Complex.exp z) z = Complex.exp z"
-- Other unknown functions are variables, with the narrowest argument type the calls allow.
#guard stmt "Sum[Subscript[a, k] z^k, {k, 0, n}] == f[z] /; Element[n, Integers] && n >= 0" ==
  "∀ (n : ℕ) (z : ℂ) (a : ℕ → ℂ) (f : ℂ → ℂ), (∑ k ∈ Finset.range (n + 1), a k * z ^ k) = f z"
#guard stmt "Mod[m, n] == m - n Floor[m/n] /; Element[m, Integers] && Element[n, Integers]" ==
  "∀ (m n : ℤ), Int.fmod m n = m - n * ⌊(m : ℝ) / (n : ℝ)⌋"
-- An all-numeral power with a non-natural exponent is ascribed piece by piece.
#guard stmt "(-1)^(1/4) == E^(I Pi/4)" ==
  "(-1 : ℂ) ^ (1 / 4 : ℂ) = Complex.exp (Complex.I * (Real.pi : ℂ) / 4)"
#guard stmt "Abs[n - 3 Floor[n/3]] == 1 /; Element[n, Integers]" ==
  "∀ (n : ℤ), |n - 3 * ⌊(n : ℝ) / 3⌋| = 1"
-- What cannot be translated is rejected with a reason.
#guard stmt "Residue[Gamma[z], {z, 0}] == 1" == "error: unsupported function Residue in Residue[Gamma[z], List[z, 0]]"
#guard stmt "Gamma[0] == ComplexInfinity" == "error: unsupported symbol ComplexInfinity"

end GenExprTests.WolframTests
