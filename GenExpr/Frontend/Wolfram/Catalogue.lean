module
public import GenExpr.Registry
public meta import GenExpr.Registry

/-!
The catalogue of Wolfram Language symbols: what each function head and constant of a Wolfram
statement stands for in Lean.

The arithmetic differs from `Builtins.arithmetic` in that it follows Wolfram semantics exactly:
`a - b` and `-a` never truncate (no `ℕ` subtraction), `a / b` is field division (no `ℕ` or `ℤ`
division), and a power with a non-integer exponent is the principal-branch complex power `cpow`
(the real `rpow` disagrees with Wolfram for negative bases, so it is not offered).

Functions are listed by carrier: every head has a complex reading, defined in `WolframFuncs` or
taken from Mathlib, and some also have readings at `ℝ`, `ℤ` or `ℕ` that agree with the complex
one wherever they apply. The cheapest applicable reading wins, so `Sin[x]` with `x : ℝ` is
`Real.sin x` and `Binomial[n, k]` with `n k : ℕ` is `Nat.choose n k`, while a complex argument
falls back to the complex function. A real reading is only listed where it agrees with the
complex function on the whole real line: `Sqrt` and `Log` have none.
-/

namespace GenExpr.Wolfram
public section

/-- The module every catalogue entry is defined in or imported through. -/
def funcsModule : String := "WolframFuncs"

private def tower : List Ty := [.nat, .int, .rat, .real, .complex]

private def arith (key template : String) (t : Ty) (prec : Nat) (argPrec : Array Nat) : Alt :=
  { key, template, params := #[t, t], result := t, transparent := true,
    computable := t.isComputable, prec, argPrec }

/-- `+ * ^` at every type, `-` from `ℤ` up and `/` from `ℚ` up. -/
def arithmetic : Array Alt := Id.run do
  let mut out : Array Alt := #[]
  for t in tower do
    out := out.push (arith "+" "{0} + {1}" t 65 #[65, 66])
    out := out.push (arith "*" "{0} * {1}" t 70 #[70, 71])
    out := out.push
      { key := "^", template := "{0} ^ {1}", params := #[t, .nat], result := t,
        transparent := true, computable := t.isComputable, prec := 75, argPrec := #[76, 76] }
    if t != .nat then
      out := out.push (arith "-" "{0} - {1}" t 65 #[65, 66])
      out := out.push
        { key := "neg", template := "-{0}", params := #[t], result := t, transparent := true,
          computable := t.isComputable, prec := 75, argPrec := #[75] }
  for t in [Ty.rat, .real, .complex] do
    out := out.push (arith "/" "{0} / {1}" t 70 #[70, 71])
    out := out.push
      { key := "^", template := "{0} ^ {1}", params := #[t, .int], result := t,
        transparent := true, computable := t.isComputable, bias := 1, prec := 75,
        argPrec := #[76, 76] }
  out := out.push
    { key := "^", template := "{0} ^ {1}", params := #[.complex, .complex], result := .complex,
      transparent := true, computable := false, bias := 2, prec := 75, argPrec := #[76, 76] }
  return out

/-- A type from its one-letter code: `N Z Q R C` for the numeric tower, `L` and `M` for a
`List ℂ` and a `Multiset ℂ`. -/
private def tyOf : Char → Ty
  | 'N' => .nat | 'Z' => .int | 'Q' => .rat | 'R' => .real
  | 'L' => Builtins.listTy .complex false | 'M' => Builtins.listTy .complex true
  | _ => .complex

/-- `head` applied to arguments of types `sig` (one letter each) is `lean arg₀ arg₁ …` of type
`ret`. -/
private def f (head lean sig : String) (ret : Char) (bias := 0) (generic := false) : Alt :=
  let params := sig.toList.toArray.map tyOf
  { key := head
    template := lean ++ String.join ((List.range params.size).map fun i => s!" \{{i}}")
    params, result := tyOf ret, computable := false, imports := #[funcsModule], bias, generic
    prec := 1023, argPrec := Array.replicate params.size 1024 }

/-- An entry with its own template, for notation such as `⌊x⌋` or `z.re`. -/
private def t (head template sig : String) (ret : Char) (prec : Nat := 1024)
    (argPrec : Nat := 0) (bias := 0) (generic := false) : Alt :=
  let params := sig.toList.toArray.map tyOf
  { key := head, template, params, result := tyOf ret, computable := false
    imports := #[funcsModule], bias, generic, prec, argPrec := Array.replicate params.size argPrec }

/-- `head` at every arity in `sig` over `ℂ`: `c "Sin" "Complex.sin" 1`. -/
private def c (head lean : String) (arity : Nat) : Alt :=
  f head lean (String.ofList (List.replicate arity 'C')) 'C'

def constants : Array Alt := #[
  t "Pi" "Real.pi" "" 'R', t "E" "Real.exp 1" "" 'R' (prec := 1023),
  t "I" "Complex.I" "" 'C', t "EulerGamma" "Real.eulerMascheroniConstant" "" 'R',
  t "GoldenRatio" "Real'.GoldenRatio" "" 'R', t "Catalan" "Real'.Catalan" "" 'R',
  t "Degree" "Real'.Degree" "" 'R', t "Glaisher" "Real'.Glaisher" "" 'R',
  t "Khinchin" "Real'.Khinchin" "" 'R']

/-- Elementary functions. -/
def elementary : Array Alt := #[
  c "Sqrt" "Complex.sqrt" 1, c "Exp" "Complex.exp" 1, c "Log" "Complex.log" 1,
  c "Log" "Complex'.logBase" 2,
  c "Sin" "Complex.sin" 1, c "Cos" "Complex.cos" 1, c "Tan" "Complex.tan" 1,
  c "Cot" "Complex'.cot" 1, c "Sec" "Complex'.sec" 1, c "Csc" "Complex'.csc" 1,
  c "Sinh" "Complex.sinh" 1, c "Cosh" "Complex.cosh" 1, c "Tanh" "Complex.tanh" 1,
  c "Coth" "Complex'.coth" 1, c "Sech" "Complex'.sech" 1, c "Csch" "Complex'.csch" 1,
  c "ArcSin" "Complex'.arcsin" 1, c "ArcCos" "Complex'.arccos" 1,
  c "ArcTan" "Complex.arctan" 1, c "ArcTan" "Complex'.arctanTwo" 2,
  c "ArcCot" "Complex'.arccot" 1, c "ArcSec" "Complex'.arcsec" 1,
  c "ArcCsc" "Complex'.arccsc" 1, c "ArcSinh" "Complex'.arcsinh" 1,
  c "ArcCosh" "Complex'.arccosh" 1, c "ArcTanh" "Complex'.arctanh" 1,
  c "ArcCoth" "Complex'.arccoth" 1, c "ArcSech" "Complex'.arcsech" 1,
  c "ArcCsch" "Complex'.arccsch" 1, c "Sinc" "Complex'.sinc" 1,
  c "ProductLog" "Complex'.productLog" 1, f "ProductLog" "Complex'.productLogBranch" "ZC" 'C',
  -- Real readings, only where they agree with the complex function on all of `ℝ`.
  f "Exp" "Real.exp" "R" 'R', f "Sin" "Real.sin" "R" 'R', f "Cos" "Real.cos" "R" 'R',
  f "Tan" "Real.tan" "R" 'R', f "Sinh" "Real.sinh" "R" 'R', f "Cosh" "Real.cosh" "R" 'R',
  f "Tanh" "Real.tanh" "R" 'R', f "ArcTan" "Real.arctan" "R" 'R',
  f "ArcSinh" "Real.arsinh" "R" 'R']

/-- Real and imaginary parts, absolute value, argument, sign, rounding and integer functions. -/
def parts : Array Alt := #[
  t "Re" "{0}.re" "C" 'R' (argPrec := 1024), t "Re" "{0}" "R" 'R',
  t "Im" "{0}.im" "C" 'R' (argPrec := 1024),
  t "Abs" "‖{0}‖" "C" 'R', t "Abs" "|{0}|" "R" 'R' (generic := true),
  t "Abs" "|{0}|" "Z" 'Z' (generic := true),
  f "Arg" "Complex.arg" "C" 'R', f "Conjugate" "(starRingEnd ℂ)" "C" 'C',
  t "Conjugate" "{0}" "R" 'R',
  f "Sign" "Complex'.csign" "C" 'C', f "Sign" "Real.sign" "R" 'R', f "Sign" "Int.sign" "Z" 'Z',
  t "Floor" "⌊{0}⌋" "R" 'Z', t "Floor" "{0}" "Z" 'Z', f "Floor" "Complex'.complexFloor" "C" 'C',
  t "Ceiling" "⌈{0}⌉" "R" 'Z', t "Ceiling" "{0}" "Z" 'Z',
  f "Ceiling" "Complex'.complexCeil" "C" 'C',
  f "Round" "Int'.nearestInt" "R" 'Z', t "Round" "{0}" "Z" 'Z',
  f "Round" "Complex'.complexRound" "C" 'C',
  f "IntegerPart" "Int'.integerPart" "R" 'Z', t "IntegerPart" "{0}" "Z" 'Z',
  f "IntegerPart" "Complex'.complexIntegerPart" "C" 'C',
  f "FractionalPart" "Int'.fractionalPart" "R" 'R',
  f "FractionalPart" "Complex'.complexFractionalPart" "C" 'C',
  t "Mod" "{0} % {1}" "NN" 'N' (prec := 70) (argPrec := 71) (generic := true),
  f "Mod" "Int.fmod" "ZZ" 'Z',
  t "Mod" "({0} - {1} * ⌊{0} / {1}⌋)" "RR" 'R' (argPrec := 71),
  t "Quotient" "{0} / {1}" "NN" 'N' (prec := 70) (argPrec := 71) (generic := true),
  f "Quotient" "Int.fdiv" "ZZ" 'Z', t "Quotient" "⌊{0} / {1}⌋" "RR" 'Z' (argPrec := 71),
  f "GCD" "Nat.gcd" "NN" 'N', f "GCD" "Int.gcd" "ZZ" 'N',
  f "LCM" "Nat.lcm" "NN" 'N', f "LCM" "Int.lcm" "ZZ" 'N',
  t "GCD" "Nat.gcd (Nat.gcd {0} {1}) {2}" "NNN" 'N' (prec := 1023) (argPrec := 1024),
  t "LCM" "Nat.lcm (Nat.lcm {0} {1}) {2}" "NNN" 'N' (prec := 1023) (argPrec := 1024),
  f "Max" "max" "NN" 'N' (generic := true), f "Max" "max" "ZZ" 'Z' (generic := true),
  f "Max" "max" "RR" 'R' (generic := true),
  f "Min" "min" "NN" 'N' (generic := true), f "Min" "min" "ZZ" 'Z' (generic := true),
  f "Min" "min" "RR" 'R' (generic := true),
  f "KroneckerDelta" "Int'.kroneckerDelta" "Z" 'Z',
  f "KroneckerDelta" "Int'.kroneckerDeltaEq" "ZZ" 'Z',
  f "DiscreteDelta" "Int'.discreteDelta" "Z" 'Z',
  f "UnitStep" "Real'.unitStep" "R" 'R', f "HeavisideTheta" "Real'.heavisideTheta" "R" 'R',
  f "DiracDelta" "Real'.diracDelta" "R" 'R']

/-- Factorials, binomials and the number-theoretic functions. -/
def discrete : Array Alt := #[
  f "Factorial" "Nat.factorial" "N" 'N', c "Factorial" "Complex'.factorial" 1,
  f "Factorial2" "Nat.doubleFactorial" "N" 'N', c "Factorial2" "Complex'.doubleFactorial" 1,
  f "Binomial" "Nat.choose" "NN" 'N', c "Binomial" "Complex'.binomial" 2,
  t "Pochhammer" "(ascPochhammer ℂ {1}).eval {0}" "CN" 'C' (prec := 1023) (argPrec := 1024),
  c "Pochhammer" "Complex'.wolframPochhammer" 2,
  f "Fibonacci" "Nat.fib" "N" 'N', t "Fibonacci" "Complex'.fibonacciFun {0} 1" "C" 'C'
    (prec := 1023) (argPrec := 1024),
  c "Fibonacci" "Complex'.fibonacciFun" 2,
  f "LucasL" "Nat'.lucasL" "N" 'N', f "CatalanNumber" "Nat'.wolframCatalanNumber" "N" 'N',
  f "StirlingS1" "Int'.stirlingS1" "NN" 'Z', f "StirlingS2" "Nat'.stirlingS2" "NN" 'N',
  f "BernoulliB" "bernoulli" "N" 'Q', f "BernoulliB" "Complex'.bernoulliBPoly" "NC" 'C',
  f "EulerE" "Int'.eulerE" "N" 'Z', f "EulerE" "Complex'.eulerEPoly" "NC" 'C',
  f "BellB" "Nat'.bellNumber" "N" 'N', f "BellB" "Complex'.bellBPoly" "NC" 'C',
  f "PartitionsP" "Nat'.partitionsP" "N" 'N', f "PartitionsQ" "Nat'.partitionsQ" "N" 'N',
  f "Prime" "Nat'.prime" "N" 'N', f "PrimePi" "Nat.primeCounting" "N" 'N',
  f "PrimePi" "Int'.primePi" "R" 'N',
  f "EulerPhi" "Nat.totient" "N" 'N', f "MoebiusMu" "Int'.moebiusMu" "N" 'Z',
  f "DivisorSigma" "Nat'.divisorSigma" "NN" 'N',
  f "CarmichaelLambda" "Nat'.carmichaelLambda" "N" 'N',
  f "JacobiSymbol" "Int'.jacobiSymbol" "ZN" 'Z', f "KroneckerSymbol" "Int'.kroneckerSymbol" "ZZ" 'Z',
  f "DigitCount" "Nat'.digitCount" "NNN" 'N', f "SquaresR" "Nat'.squaresR" "NN" 'N',
  f "RamanujanTau" "Int'.ramanujanTau" "N" 'Z',
  f "HarmonicNumber" "Complex'.wolframHarmonic" "C" 'C',
  c "HarmonicNumber" "Complex'.wolframHarmonicGen" 2,
  c "Subfactorial" "Complex'.wolframSubfactorial" 1]

/-- Gamma, beta, error and exponential-integral functions. -/
def gammaFamily : Array Alt := #[
  c "Gamma" "Complex.Gamma" 1, f "Gamma" "Real.Gamma" "R" 'R',
  c "Gamma" "Complex'.incompleteGamma" 2, c "Gamma" "Complex'.wolframGenIncompleteGamma" 3,
  c "GammaRegularized" "Complex'.wolframGammaRegularized" 2,
  c "GammaRegularized" "Complex'.wolframGenGammaRegularized" 3,
  c "InverseGammaRegularized" "Complex'.wolframInverseGammaRegularized" 2,
  c "InverseGammaRegularized" "Complex'.wolframInverseGenGammaRegularized" 3,
  c "LogGamma" "Complex'.wolframLogGamma" 1, c "PolyGamma" "Complex.digamma" 1,
  c "PolyGamma" "Complex'.wolframPolyGamma" 2,
  c "Beta" "Complex'.wolframBeta" 2, c "Beta" "Complex'.wolframIncompleteBeta" 3,
  c "Beta" "Complex'.wolframGenIncompleteBeta" 4,
  c "BetaRegularized" "Complex'.wolframBetaRegularized" 3,
  c "BetaRegularized" "Complex'.wolframGenBetaRegularized" 4,
  c "InverseBetaRegularized" "Complex'.wolframInverseBetaRegularized" 3,
  c "InverseBetaRegularized" "Complex'.wolframInverseGenBetaRegularized" 4,
  c "Erf" "Complex'.erf" 1, c "Erf" "Complex'.wolframErfGen" 2, c "Erfc" "Complex'.erfc" 1,
  c "Erfi" "Complex'.erfi" 1, c "InverseErf" "Complex'.wolframInverseErf" 1,
  c "InverseErf" "Complex'.wolframInverseErfGen" 3,
  c "InverseErfc" "Complex'.wolframInverseErfc" 1,
  c "FresnelS" "Complex'.fresnelS" 1, c "FresnelC" "Complex'.fresnelC" 1,
  c "ExpIntegralE" "Complex'.wolframExpIntegralE" 2,
  c "ExpIntegralEi" "Complex'.wolframExpIntegralEi" 1,
  c "LogIntegral" "Complex'.wolframLogIntegral" 1,
  c "SinIntegral" "Complex'.wolframSinIntegral" 1, c "CosIntegral" "Complex'.wolframCosIntegral" 1,
  c "SinhIntegral" "Complex'.wolframSinhIntegral" 1,
  c "CoshIntegral" "Complex'.wolframCoshIntegral" 1]

/-- Hypergeometric functions and their named specializations. -/
def hypergeometric : Array Alt := #[
  c "Hypergeometric0F1" "Complex'.hypergeometric0F1" 2,
  c "Hypergeometric0F1Regularized" "Complex'.hypergeometric0F1Regularized" 2,
  c "Hypergeometric1F1" "Complex'.hypergeometric1F1" 3,
  c "Hypergeometric1F1Regularized" "Complex'.hypergeometric1F1Regularized" 3,
  c "Hypergeometric2F1" "Complex'.hypergeometric2F1" 4,
  c "Hypergeometric2F1Regularized" "Complex'.hypergeometric2F1Regularized" 4,
  c "HypergeometricU" "Complex'.hypergeometricU" 3,
  f "HypergeometricPFQ" "Complex'.hypergeometricPFQ" "MMC" 'C',
  f "HypergeometricPFQRegularized" "Complex'.hypergeometricPFQRegularized" "MMC" 'C',
  c "AppellF1" "Complex'.appellF1" 6,
  f "MeijerG" "Complex'.meijerG" "LLLLC" 'C',
  f "MeijerG" "Complex'.meijerGGeneralized" "LLLLCC" 'C',
  c "WhittakerM" "Complex'.whittakerM" 3, c "WhittakerW" "Complex'.whittakerW" 3,
  c "ParabolicCylinderD" "Complex'.parabolicCylinderD" 2,
  c "HermiteH" "Complex'.hermiteH" 2, c "LaguerreL" "Complex'.laguerreL" 2,
  c "LaguerreL" "Complex'.laguerreLGen" 3,
  c "LegendreP" "Complex'.legendrePFun" 2, c "LegendreP" "Complex'.legendrePAssoc" 3,
  c "LegendreP3" "Complex'.legendrePAssoc3" 3,
  c "LegendreQ" "Complex'.legendreQFun" 2, c "LegendreQ" "Complex'.legendreQAssoc" 3,
  c "LegendreQ3" "Complex'.legendreQAssoc3" 3,
  c "ChebyshevT" "Complex'.chebyshevT" 2, c "ChebyshevU" "Complex'.chebyshevU" 2,
  c "GegenbauerC" "Complex'.gegenbauerCFun" 2, c "GegenbauerC" "Complex'.gegenbauerCFun2" 3,
  c "JacobiP" "Complex'.jacobiPFun" 4,
  f "Cyclotomic" "Complex'.cyclotomicPoly" "NC" 'C',
  f "ZernikeR" "Complex'.zernikeR" "NNC" 'C',
  f "SphericalHarmonicY" "Complex'.sphericalHarmonicYGen" "CCRR" 'C',
  c "ClebschGordan" "Complex'.clebschGordan" 6, c "ThreeJSymbol" "Complex'.threeJSymbol" 6,
  c "SixJSymbol" "Complex'.sixJSymbol" 6,
  f "NorlundB" "Complex'.norlundBPoly" "NC" 'C', f "NorlundB" "Complex'.norlundBAlpha" "NCC" 'C']

/-- Bessel-type functions. -/
def bessel : Array Alt := #[
  c "BesselJ" "Complex'.besselJ" 2, c "BesselI" "Complex'.besselI" 2,
  c "BesselY" "Complex'.besselY" 2, c "BesselK" "Complex'.besselK" 2,
  c "HankelH1" "Complex'.hankelH1" 2, c "HankelH2" "Complex'.hankelH2" 2,
  c "SphericalBesselJ" "Complex'.sphericalBesselJ" 2,
  c "SphericalBesselY" "Complex'.sphericalBesselY" 2,
  c "SphericalHankelH1" "Complex'.sphericalHankelH1" 2,
  c "SphericalHankelH2" "Complex'.sphericalHankelH2" 2,
  c "AiryAi" "Complex'.airyAi" 1, c "AiryBi" "Complex'.airyBi" 1,
  c "AiryAiPrime" "Complex'.airyAiPrime" 1, c "AiryBiPrime" "Complex'.airyBiPrime" 1,
  c "StruveH" "Complex'.struveH" 2, c "StruveL" "Complex'.struveL" 2,
  c "KelvinBer" "Complex'.kelvinBer" 1, c "KelvinBei" "Complex'.kelvinBei" 1,
  c "KelvinKer" "Complex'.kelvinKer" 1, c "KelvinKei" "Complex'.kelvinKei" 1,
  c "KelvinBer" "Complex'.kelvinBerOrder" 2, c "KelvinBei" "Complex'.kelvinBeiOrder" 2,
  c "KelvinKer" "Complex'.kelvinKerOrder" 2, c "KelvinKei" "Complex'.kelvinKeiOrder" 2]

/-- Elliptic integrals and functions, theta functions and modular functions. -/
def elliptic : Array Alt := #[
  c "EllipticK" "Complex'.ellipticK" 1, c "EllipticE" "Complex'.ellipticE" 1,
  c "EllipticE" "Complex'.ellipticEInc" 2, c "EllipticF" "Complex'.ellipticF" 2,
  c "EllipticPi" "Complex'.ellipticPi" 2, c "EllipticPi" "Complex'.ellipticPiInc" 3,
  c "JacobiZeta" "Complex'.jacobiZeta" 2,
  f "EllipticTheta" "Complex'.ellipticTheta" "NCC" 'C',
  f "EllipticThetaPrime" "Complex'.ellipticThetaPrime" "NCC" 'C',
  c "EllipticNomeQ" "Complex'.ellipticNomeQ" 1,
  c "InverseEllipticNomeQ" "Complex'.inverseEllipticNomeQ" 1,
  c "NevilleThetaC" "Complex'.nevilleThetaC" 2, c "NevilleThetaD" "Complex'.nevilleThetaD" 2,
  c "NevilleThetaN" "Complex'.nevilleThetaN" 2, c "NevilleThetaS" "Complex'.nevilleThetaS" 2,
  c "JacobiAmplitude" "Complex'.jacobiAmplitude" 2,
  c "JacobiSN" "Complex'.jacobiSN" 2, c "JacobiCN" "Complex'.jacobiCN" 2,
  c "JacobiDN" "Complex'.jacobiDN" 2, c "JacobiCD" "Complex'.jacobiCD" 2,
  c "JacobiCS" "Complex'.jacobiCS" 2, c "JacobiDC" "Complex'.jacobiDC" 2,
  c "JacobiDS" "Complex'.jacobiDS" 2, c "JacobiNC" "Complex'.jacobiNC" 2,
  c "JacobiND" "Complex'.jacobiND" 2, c "JacobiNS" "Complex'.jacobiNS" 2,
  c "JacobiSC" "Complex'.jacobiSC" 2, c "JacobiSD" "Complex'.jacobiSD" 2,
  c "InverseJacobiSN" "Complex'.inverseJacobiSN" 2, c "InverseJacobiCN" "Complex'.inverseJacobiCN" 2,
  c "InverseJacobiDN" "Complex'.inverseJacobiDN" 2, c "InverseJacobiCD" "Complex'.inverseJacobiCD" 2,
  c "InverseJacobiCS" "Complex'.inverseJacobiCS" 2, c "InverseJacobiDC" "Complex'.inverseJacobiDC" 2,
  c "InverseJacobiDS" "Complex'.inverseJacobiDS" 2, c "InverseJacobiNC" "Complex'.inverseJacobiNC" 2,
  c "InverseJacobiND" "Complex'.inverseJacobiND" 2, c "InverseJacobiNS" "Complex'.inverseJacobiNS" 2,
  c "InverseJacobiSC" "Complex'.inverseJacobiSC" 2, c "InverseJacobiSD" "Complex'.inverseJacobiSD" 2,
  c "WeierstrassP" "Complex'.weierstrassP" 3, c "WeierstrassPPrime" "Complex'.weierstrassPPrime" 3,
  c "WeierstrassSigma" "Complex'.weierstrassSigma" 3,
  c "WeierstrassZeta" "Complex'.weierstrassZeta" 3,
  c "InverseWeierstrassP" "Complex'.inverseWeierstrassP" 3,
  c "DedekindEta" "Complex'.dedekindEta" 1, c "KleinInvariantJ" "Complex'.kleinInvariantJ" 1,
  c "ModularLambda" "Complex'.modularLambda" 1]

/-- Zeta and polylogarithm functions, and the remaining special functions. -/
def zetaFamily : Array Alt := #[
  c "Zeta" "riemannZeta" 1, c "Zeta" "Complex'.hurwitzZeta" 2,
  c "ZetaClassical" "Complex'.zetaClassical" 2,
  c "PolyLog" "Complex'.polyLog" 2, f "PolyLog" "Complex'.nielsenPolyLog" "CNC" 'C',
  c "LerchPhi" "Complex'.lerchPhi" 3,
  c "RiemannSiegelTheta" "Complex'.riemannSiegelTheta" 1,
  c "RiemannSiegelZ" "Complex'.riemannSiegelZ" 1,
  f "StieltjesGamma" "Complex'.stieltjesGamma" "N" 'C',
  c "RamanujanTauTheta" "Complex'.ramanujanTauTheta" 1,
  c "RamanujanTauL" "Complex'.ramanujanTauL" 1, c "RamanujanTauZ" "Complex'.ramanujanTauZ" 1,
  c "MathieuC" "Complex'.mathieuC" 3, c "MathieuS" "Complex'.mathieuS" 3,
  c "MathieuCPrime" "Complex'.mathieuCPrime" 3, c "MathieuSPrime" "Complex'.mathieuSPrime" 3,
  c "MathieuCharacteristicA" "Complex'.mathieuCharacteristicA" 2,
  c "MathieuCharacteristicB" "Complex'.mathieuCharacteristicB" 2,
  c "MathieuCharacteristicExponent" "Complex'.mathieuCharacteristicExponent" 2,
  c "SpheroidalPS" "Complex'.spheroidalPS" 4, c "SpheroidalQS" "Complex'.spheroidalQS" 4,
  c "SpheroidalS1" "Complex'.spheroidalS1" 4, c "SpheroidalS2" "Complex'.spheroidalS2" 4,
  c "SpheroidalPSPrime" "Complex'.spheroidalPSPrime" 4,
  c "SpheroidalQSPrime" "Complex'.spheroidalQSPrime" 4,
  c "SpheroidalS1Prime" "Complex'.spheroidalS1Prime" 4,
  c "SpheroidalS2Prime" "Complex'.spheroidalS2Prime" 4,
  c "SpheroidalEigenvalue" "Complex'.spheroidalEigenvalue" 3]

def functions : Array Alt :=
  constants ++ elementary ++ parts ++ discrete ++ gammaFamily ++ hypergeometric ++ bessel ++
    elliptic ++ zetaFamily

/-- Everything a Wolfram statement can refer to, before its own function variables. -/
def catalogue : Registry := { alts := arithmetic ++ functions }

/-- Whether `name` is a function head or constant of the catalogue. -/
def isKnown (name : String) : Bool := catalogue.alts.any (·.key == name)

end
end GenExpr.Wolfram
