module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Primorial

namespace GenExpr.Funcs
public section

/-- The signed extension of the Lucas numbers to negative indices. -/
def LucasL (n : ℤ) : ℤ :=
  let (a,b) := Nat.fastFibAux n.natAbs
  let value : ℤ := (2 * b - a : ℕ)
  if n < 0 && n.natAbs % 2 == 1 then -value else value

def DedekindPsi (n : ℕ) : ℕ :=
  if n == 0 then 0 else
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1)

def subfactorial (n : ℕ) : ℕ :=
  ((List.range n).foldl (fun (a,b) k => (b, (k + 1) * (a + b))) (1,0)).1

def primorial (n : ℕ) : ℕ := _root_.primorial n

/-- The finite sum of a hypergeometric series with a nonpositive integer upper parameter.
Outside this domain the value is zero. Numerical verification checks termination separately. -/
def hypergeom (upper lower : List ℚ) (z : ℚ) : ℚ :=
  let stops := upper.filterMap fun x =>
    if x.den == 1 && x.num ≤ 0 then some x.num.natAbs else none
  match stops.min? with
  | none => 0
  | some last =>
    let rising (a : ℚ) (k : ℕ) : ℚ :=
      ∏ j ∈ Finset.range k, (a + (j : ℚ))
    ∑ k ∈ Finset.range (last + 1),
      ((upper.map (rising · k)).prod * z ^ k) /
        ((lower.map (rising · k)).prod * (k.factorial : ℚ))

end
end GenExpr.Funcs
