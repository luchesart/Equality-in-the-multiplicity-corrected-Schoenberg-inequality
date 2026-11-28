import PolynomialGeometry.CompressionDet
import Mathlib.Algebra.Ring.GeomSum

/-! Inverse finite quadrature on the circle using the row and column identities
of a square weighted Vandermonde matrix. -/

open scoped BigOperators Matrix
open Matrix

namespace SchoenbergStarter

private theorem star_mul_unit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  simp

private theorem star_pow_mul_pow_le {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ} (h : a ≤ b) :
    star (z^a) * z^b = z^(b-a) := by
  have he : b = a + (b-a) := (Nat.add_sub_of_le h).symm
  conv_lhs => rhs; rw [he, pow_add]
  rw [← mul_assoc, star_pow, ← mul_pow, star_mul_unit hz, one_pow, one_mul]

/-- Vanishing moments through order K−1 of K unit nodes force equal positive
weights and node ratios which are K-th roots of unity. -/
theorem circle_moments_rigidity {K : ℕ} (u : Fin K → ℂ) (t : Fin K → ℝ)
    (ht : ∀ i, 0 < t i) (hsum : ∑ i, t i = 1) (hu : ∀ i, ‖u i‖ = 1)
    (hm : ∀ j : ℕ, 0 < j → j < K → ∑ i, (t i : ℂ) * u i ^ j = 0) :
    (∀ i, t i = 1 / (K : ℝ)) ∧ ∀ i b, (u i / u b)^K = 1 := by
  classical
  let a (i : Fin K) : ℂ := (Real.sqrt (t i) : ℂ)
  let V : Matrix (Fin K) (Fin K) ℂ := fun i j => a i * u i ^ j.val
  have ha (i) : star (a i) = a i := by simp [a]
  have ha2 (i) : a i * a i = (t i : ℂ) := by
    simpa [a, ← Complex.ofReal_mul, ← sq] using congrArg Complex.ofReal (Real.sq_sqrt (ht i).le)
  have ha0 (i) : a i ≠ 0 := by
    have h0 : 0 < Real.sqrt (t i) := Real.sqrt_pos.mpr (ht i)
    change (↑(Real.sqrt (t i)) : ℂ) ≠ 0
    exact_mod_cast h0.ne'
  have hu0 (i) : u i ≠ 0 := by
    intro h
    simpa [h] using hu i
  have hdot (j k : Fin K) (hjk : j.val ≤ k.val) :
      (Vᴴ * V) j k = ∑ i, (t i : ℂ) * u i^(k.val-j.val) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.conjTranspose_apply, V, StarMul.star_mul, ha]
    calc
      _ = (a i * a i) * (star ((u i)^j.val) * (u i)^k.val) := by ring
      _ = _ := by rw [ha2, star_pow_mul_pow_le (hu i) hjk]
  have above (j k : Fin K) (h : j < k) : (Vᴴ * V) j k = 0 := by
    rw [hdot j k h.le]
    exact hm _ (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans_lt k.isLt)
  have gram : Vᴴ * V = 1 := by
    ext j k
    rcases lt_trichotomy j k with h | rfl | h
    · rw [Matrix.one_apply_ne h.ne, above j k h]
    · rw [Matrix.one_apply_eq, hdot j j le_rfl, Nat.sub_self]
      simp only [pow_zero, mul_one, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]
    · have hstar := congrArg star (above k j h)
      have hherm : (Vᴴ * V)ᴴ = Vᴴ * V := by simp
      change (Vᴴ * V)ᴴ j k = star (0 : ℂ) at hstar
      rw [hherm, star_zero] at hstar
      rw [hstar, Matrix.one_apply_ne h.ne']
  have gram' : V * Vᴴ = 1 := Matrix.mul_eq_one_comm.mp gram
  have hrow (i b : Fin K) :
      (V * Vᴴ) i b = (a i * a b) * ∑ j : Fin K, (u i / u b)^j.val := by
    have hb : star (u b) = (u b)⁻¹ := eq_inv_of_mul_eq_one_left (star_mul_unit (hu b))
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [V, Matrix.conjTranspose_apply, StarMul.star_mul, ha, star_pow, hb, div_eq_mul_inv, mul_pow]
    ring
  constructor
  · intro i
    have h := congrArg (fun A : Matrix (Fin K) (Fin K) ℂ => A i i) gram'
    change (V * Vᴴ) i i = (1 : Matrix (Fin K) (Fin K) ℂ) i i at h
    simp [hrow, ha2, hu0] at h
    have h' : (t i * K : ℝ) = 1 := by exact_mod_cast h
    have hK : K ≠ 0 := Nat.ne_of_gt ((Nat.zero_le _).trans_lt i.isLt)
    exact (eq_div_iff (Nat.cast_ne_zero.mpr hK)).mpr h'
  · intro i b
    by_cases hib : i = b
    · simp [hib, hu0]
    have h := congrArg (fun A : Matrix (Fin K) (Fin K) ℂ => A i b) gram'
    change (V * Vᴴ) i b = (1 : Matrix (Fin K) (Fin K) ℂ) i b at h
    rw [Matrix.one_apply_ne hib, hrow] at h
    have hsum0 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (ha0 i) (ha0 b))
    have hg := geom_sum_mul (u i / u b) K
    rw [← Fin.sum_univ_eq_sum_range, hsum0, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm

end SchoenbergStarter
