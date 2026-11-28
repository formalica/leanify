module

public import GenExpr.Functions.Discrete
import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.RingTheory.Polynomial.Pochhammer

open scoped BigOperators

namespace GenExpr.Functions
public section

noncomputable section

/-! ## Direct calls -/

def primepi (n : ℕ) : ℕ := Nat.primeCounting n
def mu (n : ℕ) : ℤ := ArithmeticFunction.moebius n
def sigma_k (k n : ℕ) : ℕ := ArithmeticFunction.sigma k n
def omega (n : ℕ) : ℕ := ArithmeticFunction.cardDistinctFactors n
def Omega (n : ℕ) : ℕ := ArithmeticFunction.cardFactors n
def liouville (n : ℕ) : ℤ := ArithmeticFunction.liouville n
def carmichael (n : ℕ) : ℕ := ArithmeticFunction.carmichael n
def valuation (n p : ℕ) : ℕ := n.factorization p  -- prime p
def Jacobi (a : ℤ) (b : ℕ) : ℤ := jacobiSym a b  -- odd positive b
def Bell (n : ℕ) : ℕ := Nat.bell n
def Stirling2 (n k : ℕ) : ℕ := Nat.stirlingSecond n k
def Catalan (n : ℕ) : ℕ := catalan n
def Fibonacci (n : ℕ) : ℕ := Nat.fib n
def Bernoulli (n : ℕ) : ℚ := bernoulli n  -- B₁ = -1/2
def HarmonicNumber (n : ℕ) : ℚ := harmonic n
def numerator (x : ℚ) : ℤ := x.num
def denominator (x : ℚ) : ℕ := x.den

namespace Unsigned

def Stirling1 (n k : ℕ) : ℕ := Nat.stirlingFirst n k

end Unsigned

namespace ForNat

def RisingFactorial (x k : ℕ) : ℕ := x.ascFactorial k
def FallingFactorial (x k : ℕ) : ℕ := x.descFactorial k

end ForNat

namespace ForInt

def sign (x : ℤ) : ℤ := x.sign
def binomial (x : ℤ) (k : ℕ) : ℤ := Ring.choose x k

end ForInt

namespace ForRat

def abs (x : ℚ) : ℚ := _root_.abs x
def round (x : ℚ) : ℤ := _root_.round x
def fract (x : ℚ) : ℚ := Int.fract x
def binomial (x : ℚ) (k : ℕ) : ℚ := Ring.choose x k

end ForRat

namespace ForReal

def ceiling (x : ℝ) : ℤ := Int.ceil x
def floor (x : ℝ) : ℤ := Int.floor x
def round (x : ℝ) : ℤ := _root_.round x
def fract (x : ℝ) : ℝ := Int.fract x
def sign (x : ℝ) : ℝ := Real.sign x
def binomial (x : ℝ) (k : ℕ) : ℝ := Ring.choose x k
def Gamma (x : ℝ) : ℝ := Real.Gamma x

end ForReal

namespace NatResult

def ceiling (x : ℝ) : ℕ := Nat.ceil x

end NatResult

def arcsin (x : ℝ) : ℝ := Real.arcsin x
def arccos (x : ℝ) : ℝ := Real.arccos x
def arctan (x : ℝ) : ℝ := Real.arctan x
def sinh (x : ℝ) : ℝ := Real.sinh x
def cosh (x : ℝ) : ℝ := Real.cosh x
def tanh (x : ℝ) : ℝ := Real.tanh x
def arsinh (x : ℝ) : ℝ := Real.arsinh x
def arcosh (x : ℝ) : ℝ := Real.arcosh x
def artanh (x : ℝ) : ℝ := Real.artanh x
def EulerGamma : ℝ := Real.eulerMascheroniConstant

namespace ForComplex

def Re (z : ℂ) : ℝ := z.re
def Im (z : ℂ) : ℝ := z.im
def conj (z : ℂ) : ℂ := star z
def arg (z : ℂ) : ℝ := Complex.arg z
def abs (z : ℂ) : ℝ := norm z
def exp (z : ℂ) : ℂ := Complex.exp z
def log (z : ℂ) : ℂ := Complex.log z
def sin (z : ℂ) : ℂ := Complex.sin z
def cos (z : ℂ) : ℂ := Complex.cos z
def tan (z : ℂ) : ℂ := Complex.tan z
def Gamma (z : ℂ) : ℂ := Complex.Gamma z

end ForComplex

def digamma (z : ℂ) : ℂ := Complex.digamma z
def zeta (z : ℂ) : ℂ := riemannZeta z
def «2F1» (a b c z : ℂ) : ℂ := ordinaryHypergeometric a b c z
def BesselJ (a z : ℂ) : ℂ := Complex.besselJ a z

/-! ## Calls with a fixed or changed argument -/

def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)  -- prime(1) = 2
def nextprime (n : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.primeCounting n)
def sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n
def tau (n : ℕ) : ℕ := ArithmeticFunction.sigma 0 n
def partition (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

def sec (x : ℝ) : ℝ := 1 / Real.cos x
def csc (x : ℝ) : ℝ := 1 / Real.sin x
def cot (x : ℝ) : ℝ := 1 / Real.tan x
def sech (x : ℝ) : ℝ := 1 / Real.cosh x
def csch (x : ℝ) : ℝ := 1 / Real.sinh x
def coth (x : ℝ) : ℝ := 1 / Real.tanh x

namespace ForReal

def zeta (x : ℝ) : ℝ := (riemannZeta (x : ℂ)).re

end ForReal

namespace ForComplex

def sqrt (z : ℂ) : ℂ := z ^ (1 / 2 : ℂ)

end ForComplex

/-! ## Several operations -/

def Stirling1 (n k : ℕ) : ℤ := (descPochhammer ℤ n).coeff k

namespace ForRat

def Pochhammer (x : ℚ) (k : ℕ) : ℚ := (ascPochhammer ℚ k).eval x
def FallingFactorial (x : ℚ) (k : ℕ) : ℚ := (descPochhammer ℚ k).eval x

end ForRat

namespace ForComplex

def Pochhammer (x : ℂ) (k : ℕ) : ℂ := (ascPochhammer ℂ k).eval x

end ForComplex

namespace Polynomials

def Bernoulli (n : ℕ) (x : ℚ) : ℚ := (Polynomial.bernoulli n).eval x

end Polynomials

def ChebyshevT (n : ℤ) (x : ℝ) : ℝ := (Polynomial.Chebyshev.T ℝ n).eval x
def ChebyshevU (n : ℤ) (x : ℝ) : ℝ := (Polynomial.Chebyshev.U ℝ n).eval x

end
end
end GenExpr.Functions
