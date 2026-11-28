import SchoenbergStarter.BoundaryDefinitions
import Mathlib.Algebra.Ring.GeomSum

/-! The origin jet of the boundary polynomial uses only identities in ℂ[X]. -/
noncomputable section
open Polynomial
open scoped BigOperators

namespace SchoenbergStarter.Boundary

/-- Multiplying the geometric sum by its denominator recovers the prescribed power. -/
theorem boundaryFactor_spec (m k : ℕ) (hk : 0 < k) :
    (1 - X) * boundaryFactor m k = (1 - X ^ m) ^ k := by
  have hsum : (1 - X) * (∑ j ∈ Finset.range m, (X : ℂ[X]) ^ j) = 1 - X ^ m := by
    exact mul_neg_geom_sum X m
  unfold boundaryFactor
  rw [← mul_assoc, hsum, ← pow_succ']
  congr 1
  omega

theorem boundaryFactor_eval_zero (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    (boundaryFactor m k).eval 0 = 1 := by
  have h := congrArg (Polynomial.eval (0 : ℂ)) (boundaryFactor_spec m k (by omega))
  simpa [zero_pow (by omega : m ≠ 0)] using h

/-- Taylor expansion in a polynomial argument, retaining an exact polynomial remainder. -/
private theorem binomial_first_order (Y : ℂ[X]) (k : ℕ) :
    ∃ Q : ℂ[X], (1 - Y)^k = 1 - C (k : ℂ) * Y + Y^2 * Q := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Q * (1 - Y) + C (k : ℂ), ?_⟩
    rw [pow_succ, hQ]
    push_cast
    simp only [map_add, map_one]
    ring

/-- The product equals 1 + k X^(m+1) modulo X^(m+2). -/
theorem trinomial_product_jet (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    X^(m+2) ∣ trinomial m k * boundaryFactor m k - 1 - C (k : ℂ) * X^(m+1) := by
  obtain ⟨Q, hQ⟩ := binomial_first_order (X^m) k
  let L : ℂ[X] := -C (k : ℂ) + X^m * Q
  have hspec := boundaryFactor_spec m k (by omega)
  have hx : (X : ℂ[X])^2 * X^(m-2) = X^m := by
    rw [← pow_add, show 2 + (m-2) = m by omega]
  have hpoly : (1-X) * boundaryFactor m k = 1 + X^2 * X^(m-2) * L := by
    rw [hx, hspec, hQ]
    dsimp only [L]
    ring
  let V : ℂ[X] := (1+X) * X^(m-2) * L + boundaryFactor m k
  have hsmall : boundaryFactor m k - 1 - X = X^2 * V := by
    dsimp only [V]
    linear_combination (1+X) * hpoly
  have hpow : ((X : ℂ[X])^m)^2 = X^m * X^2 * X^(m-2) := by
    rw [sq, mul_assoc, hx]
  refine ⟨X^(m-2) * Q + C (k : ℂ) * V, ?_⟩
  calc
    _ = (X^m)^2 * Q + C (k : ℂ) * X^m * (boundaryFactor m k - 1 - X) := by
      rw [trinomial, add_mul, hspec, hQ, pow_succ (X : ℂ[X]) m]
      ring
    _ = _ := by rw [hsmall, hpow, pow_add]; ring

/-- The product is one through degree m. -/
theorem trinomial_product_dvd (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    X^(m+1) ∣ trinomial m k * boundaryFactor m k - 1 := by
  obtain ⟨Q, hQ⟩ := trinomial_product_jet m k hm hk
  refine ⟨C (k : ℂ) + X * Q, ?_⟩
  rw [pow_succ (X : ℂ[X]) (m+1)] at hQ
  linear_combination hQ

/-- The first nonconstant coefficient equals the multiplicity parameter k. -/
theorem trinomial_product_lead (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    (trinomial m k * boundaryFactor m k).coeff (m+1) = (k : ℂ) := by
  have h := X_pow_dvd_iff.mp (trinomial_product_jet m k hm hk) (m+1) (by omega)
  simpa [coeff_sub, coeff_one, coeff_C_mul_X_pow, sub_eq_zero] using h

end SchoenbergStarter.Boundary
