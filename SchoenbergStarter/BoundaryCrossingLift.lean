import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Passing from a real disk polynomial to a numerator over X^B in Proposition 5.1. -/
noncomputable section
open Polynomial

namespace SchoenbergStarter.Crossing

/-- A zero constant term removes the top degree after reflection. -/
private theorem reflected_degree (n : ℕ) (G : ℝ[X]) (hd : G.natDegree ≤ n+1)
    (hz : G.eval 0 = 0) : (reflect (n+1) G).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_reflect]
  rcases Nat.eq_or_lt_of_le (show n+1 ≤ j by omega) with h | h
  · subst j
    simpa [coeff_zero_eq_eval_zero] using hz
  · rw [revAt_eq_self_of_lt h]
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)

/-- Reflecting the coefficients and inverting the boundary parameter preserves
all crossing values. The numerator is a polynomial over the reals. -/
theorem lift_positive_nodes (B : ℕ) (hB : 2 ≤ B) (G : ℝ[X]) (hG : G ≠ 0)
    (hd : G.natDegree = B-1) (h0 : G.eval 0 = 0) (s : Finset ℂ)
    (hs : s.card = 2*B-3)
    (hvals : ∀ z ∈ s, ‖z‖ = 1 ∧ ((G.map Complex.ofRealHom).eval z).im = 0 ∧
      0 < ((G.map Complex.ofRealHom).eval z).re) :
    ∃ (N : ℝ[X]) (v : Finset ℂ), N.eval 0 ≠ 0 ∧ N.natDegree ≤ B-2 ∧ v.card = 2*B-3 ∧
      ∀ b ∈ v, ‖b‖ = 1 ∧ (b*(N.map Complex.ofRealHom).eval b / b^B).im = 0 ∧
        0 < (b*(N.map Complex.ofRealHom).eval b / b^B).re := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, B = n+2 := ⟨B-2, by omega⟩
  let N := reflect (n+1) G
  have hdeg : G.natDegree = n+1 := by simpa using hd
  have hd' := hdeg.le
  have hN0 : N.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    change (reflect (n+1) G).coeff 0 ≠ 0
    rw [coeff_reflect, revAt_zero, ← hdeg]
    exact leadingCoeff_ne_zero.mpr hG
  let invNode : ℂ ↪ ℂ := ⟨Inv.inv, inv_injective⟩
  refine ⟨N,s.map invNode,hN0,
    by simpa [N] using reflected_degree n G hd' h0, by simpa using hs, ?_⟩
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨hn, hi, hp⟩ := hvals z hz
  change ‖z⁻¹‖ = 1 ∧ _
  have hz0 : z ≠ 0 := fun h => by simp [h] at hn
  letI := invertibleOfNonzero hz0
  have hr : (N.map Complex.ofRealHom).eval z⁻¹ * z^(n+1) = (G.map Complex.ofRealHom).eval z := by
    simpa only [N, eval_map, invOf_eq_inv] using
      eval₂_reflect_mul_pow Complex.ofRealHom z (n+1) G hd'
  have he : z⁻¹ * (N.map Complex.ofRealHom).eval z⁻¹ / (z⁻¹)^(n+2) =
      (G.map Complex.ofRealHom).eval z := by
    rw [← hr, inv_pow, div_inv_eq_mul, pow_succ z (n+1)]
    field_simp
  exact ⟨by simp [hn], (congrArg Complex.im he).trans hi, (congrArg Complex.re he).symm ▸ hp⟩

end SchoenbergStarter.Crossing
