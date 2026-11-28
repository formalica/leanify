module

import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.NumberTheory.PellMatiyasevic

namespace GenExpr.Functions
public section

def Pell (n : ℕ) : ℕ := Pell.yn (a := 2) (by decide) n

def Lucas (n : ℕ) : ℕ :=
  let (f, g) := Nat.fastFibAux n
  2 * g - f

def digitSum (base n : ℕ) : ℕ := (Nat.digits base n).sum
def popcount (n : ℕ) : ℕ := (Nat.digits 2 n).sum

end
end GenExpr.Functions
