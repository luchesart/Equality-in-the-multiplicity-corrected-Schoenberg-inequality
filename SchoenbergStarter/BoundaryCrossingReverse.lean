import SchoenbergStarter.BoundaryCrossingRay
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Reversing the variable extends the exterior rational function across the
closed disk. Its numerator vanishes at zero and its denominator has no zeros there. -/

open Polynomial Metric

namespace SchoenbergStarter.Crossing

private theorem reflect_eval_inv (Q : ℂ[X]) (n : ℕ) (hn : Q.natDegree ≤ n)
    (b : ℂ) (hb : b ≠ 0) :
    (reflect n Q).eval b⁻¹ * b^n = Q.eval b := by
  letI := invertibleOfNonzero hb
  simpa only [invOf_eq_inv, eval₂_id] using eval₂_reflect_mul_pow (RingHom.id ℂ) b n Q hn

private theorem reverse_nonzero_on_disk (P : ℂ[X]) (hP : P ≠ 0)
    (hroot : ∀ z : ℂ, P.IsRoot z → ‖z‖ < 1)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : P.reverse.eval z ≠ 0 := by
  by_cases h0 : z = 0
  · subst z
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hP
  · intro h
    have hr := reflect_eval_inv P _ le_rfl z⁻¹ (inv_ne_zero h0)
    rw [inv_inv] at hr
    change P.reverse.eval z * _ = _ at hr
    rw [h, zero_mul] at hr
    have hlt := hroot z⁻¹ hr.symm
    rw [norm_inv] at hlt
    exact (not_lt_of_ge ((one_le_inv₀ (norm_pos_iff.mpr h0)).mpr
      (by simpa only [mem_closedBall, dist_zero_right] using hz))) hlt

private theorem reversed_ratio (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X]) (hP : P.natDegree = B)
    (hdeg : N.natDegree ≤ B-2) (b : ℂ) (hb : b ≠ 0) (hden : P.reverse.eval b⁻¹ ≠ 0) :
    (X * reflect (B-2) N).eval b⁻¹ / P.reverse.eval b⁻¹ = b * N.eval b / P.eval b := by
  have hn := reflect_eval_inv N (B-2) hdeg b hb
  have hp := reflect_eval_inv P P.natDegree le_rfl b hb
  change P.reverse.eval b⁻¹ * b ^ P.natDegree = P.eval b at hp
  rw [hP, show B = (B-2)+2 by omega, pow_add] at hp
  rw [← hn, ← hp, eval_mul, eval_X]
  field_simp [hb, hden]

/-- Each ray from zero has a strictly nonzero boundary value of b N(b)/P(b). -/
theorem rational_boundary_ray (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X]) (hN : N ≠ 0)
    (hP : P.natDegree = B) (hdeg : N.natDegree ≤ B-2)
    (hroot : ∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ b * N.eval b / P.eval b = (t : ℂ)*v := by
  let Q : ℂ[X] := X * reflect (B-2) N
  let g := fun z : ℂ => Q.eval z / P.reverse.eval z
  have hP0 : P ≠ 0 := fun hp => by simp [hp] at hP; omega
  have hden := reverse_nonzero_on_disk P hP0 hroot
  have hc : ContinuousOn g (closedBall 0 1) :=
    Q.continuous.continuousOn.div P.reverse.continuous.continuousOn hden
  have hd : DifferentiableOn ℂ g (ball 0 1) :=
    Q.differentiableOn.div P.reverse.differentiableOn (fun z hz => hden z (ball_subset_closedBall hz))
  have hg0 : g 0 = 0 := by simp [g, Q]
  have hn : ∃ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := by
    have hQ : Q ≠ 0 := mul_ne_zero X_ne_zero (mt reflect_eq_zero_iff.mp hN)
    have hinf := infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 zero_lt_one)
    obtain ⟨z, hz, hqr⟩ := hinf.exists_notMem_finite (finite_setOf_isRoot hQ)
    exact ⟨z, hz, div_ne_zero hqr (hden z (ball_subset_closedBall hz))⟩
  obtain ⟨z, hz, t, ht, hg⟩ := disk_boundary_ray g hc hd hg0 hn v hv
  have hz0 : z ≠ 0 := fun hz0 => by simp [hz0] at hz
  have hzD : z ∈ closedBall (0 : ℂ) 1 := by simp [mem_closedBall, dist_zero_right, hz]
  have h := reversed_ratio B hB N P hP hdeg z⁻¹ (inv_ne_zero hz0) (by simpa using hden z hzD)
  rw [inv_inv] at h
  exact ⟨z⁻¹, by simp [norm_inv, hz], t, ht, h.symm.trans hg⟩

/-- A negative crossing to remove from the full real crossing count, and a
nonreal value ensuring that its crossing polynomial is not identically zero. -/
theorem rational_boundary_values (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X]) (hN : N ≠ 0)
    (hP : P.natDegree = B) (hdeg : N.natDegree ≤ B-2)
    (hroot : ∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) :
    (∃ b : ℂ, ‖b‖ = 1 ∧ (b * N.eval b / P.eval b).im = 0 ∧ (b * N.eval b / P.eval b).re < 0) ∧
    ∃ b : ℂ, ‖b‖ = 1 ∧ (b * N.eval b / P.eval b).im ≠ 0 := by
  constructor
  · obtain ⟨b, hb, t, ht, he⟩ := rational_boundary_ray B hB N P hN hP hdeg hroot (-1) (by simp)
    exact ⟨b, hb, by simp [he], by simpa [he] using ht⟩
  · obtain ⟨b, hb, t, ht, he⟩ := rational_boundary_ray B hB N P hN hP hdeg hroot Complex.I Complex.norm_I
    exact ⟨b, hb, by simpa [he] using ht.ne'⟩

end SchoenbergStarter.Crossing
