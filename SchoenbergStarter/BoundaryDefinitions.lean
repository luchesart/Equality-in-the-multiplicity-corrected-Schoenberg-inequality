import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Polynomial factors in the boundary construction of Proposition 5.2. -/
noncomputable section
open Polynomial
open scoped BigOperators

namespace SchoenbergStarter.Boundary

/-- The remaining factor of degree `m`, with constant coefficient one. -/
def trinomial (m k : ℕ) : ℂ[X] := 1 - X + C (k : ℂ) * X ^ m

/-- Polynomial form of the boundary factor `(1-X^m)^k/(1-X)` for positive `m` and `k`. -/
def boundaryFactor (m k : ℕ) : ℂ[X] :=
  (∑ j ∈ Finset.range m, X ^ j) * (1 - X ^ m) ^ (k - 1)

end SchoenbergStarter.Boundary
