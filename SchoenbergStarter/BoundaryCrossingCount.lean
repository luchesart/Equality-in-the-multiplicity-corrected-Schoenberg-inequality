import SchoenbergStarter.BoundaryCrossingReverse
import SchoenbergStarter.BoundaryCrossingUpper
import SchoenbergStarter.BoundaryCrossingLift
import SchoenbergStarter.BoundaryCrossingSharp

/-! The two assertions of Proposition 5.1 for the actual boundary values of N/P. -/

noncomputable section
open Polynomial

namespace SchoenbergStarter.Crossing

/-- Points on the unit circle whose boundary value belongs to the nonnegative real ray. -/
def nonnegativeCrossings (N P : ℂ[X]) : Set ℂ :=
  {b | ‖b‖ = 1 ∧ (b * N.eval b / P.eval b).im = 0 ∧ 0 ≤ (b * N.eval b / P.eval b).re}

/-- All hypotheses of the upper bound are on the input polynomials. -/
theorem boundary_crossing_bound (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X])
    (hN : N ≠ 0) (hP : P.natDegree = B) (hd : N.natDegree ≤ B-2)
    (hr : ∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) :
    (nonnegativeCrossings N P).Finite ∧ (nonnegativeCrossings N P).ncard ≤ 2*B-3 := by
  obtain ⟨hneg,hother⟩ := rational_boundary_values B hB N P hN hP hd hr
  have hc (z : ℂ) (hu : ‖z‖ = 1) : P.eval z ≠ 0 :=
    fun hz => (hr z hz).ne hu
  exact nonnegative_boundary_set_bound B N P hB hd hP hc hother hneg

/-- The sharp example has real coefficients and a true pole of order B at
zero. Every nonnegative crossing of this example is strictly positive. -/
theorem boundary_crossing_attainment (B : ℕ) (hB : 2 ≤ B) :
    ∃ N : ℝ[X], N.eval 0 ≠ 0 ∧ N.natDegree ≤ B-2 ∧
      let S := nonnegativeCrossings (N.map Complex.ofRealHom) (X^B)
      S.Finite ∧ S.ncard = 2*B-3 ∧ ∀ b ∈ S, 0 < (b * (N.map Complex.ofRealHom).eval b / b^B).re := by
  classical
  obtain ⟨G,s,hG,hdeg,h0,hcards,hvals⟩ := sharp_disk_polynomial B hB
  obtain ⟨N,v,hN0,hNdeg,hcard,hv⟩ :=
    lift_positive_nodes B hB G hG hdeg h0 s hcards hvals
  refine ⟨N, hN0, hNdeg, ?_⟩
  let M := N.map Complex.ofRealHom
  let S := nonnegativeCrossings M (X^B)
  change S.Finite ∧ S.ncard = 2*B-3 ∧ ∀ b ∈ S, 0 < (b * M.eval b / b^B).re
  have hne : N ≠ 0 := fun h => hN0 (by simp [h])
  have hM : M ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hne
  have hd : M.natDegree ≤ B-2 := by
    simpa only [M, natDegree_map_eq_of_injective Complex.ofRealHom.injective] using hNdeg
  have hr (z : ℂ) (hz : (X^B : ℂ[X]).IsRoot z) : ‖z‖ < 1 := by
    have hzpow : z^B = 0 := by simpa [Polynomial.IsRoot] using hz
    have hz0 : z = 0 := by by_contra h; exact (pow_ne_zero B h) hzpow
    simp [hz0]
  obtain ⟨hfin,hub⟩ := boundary_crossing_bound B hB M (X^B) hM (natDegree_X_pow B) hd hr
  change S.ncard ≤ 2*B-3 at hub
  have hsub : v ⊆ hfin.toFinset := by
    intro b hb
    obtain ⟨hn,hi,hp⟩ := hv b hb
    apply hfin.mem_toFinset.mpr
    simpa only [nonnegativeCrossings, Set.mem_setOf_eq, eval_pow, eval_X, M]
      using And.intro hn (And.intro hi hp.le)
  have heq : v = hfin.toFinset := Finset.eq_of_subset_of_card_le hsub (by
    rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]
    exact hub)
  refine ⟨hfin, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin, ← heq, hcard]
  · intro b hb
    exact (hv b (heq ▸ hfin.mem_toFinset.mpr hb)).2.2

/-- Proposition 5.1. The upper bound holds for all admissible complex rational
functions, and every degree has an extremizer with denominator X^B. -/
theorem sharp_boundary_count (B : ℕ) (hB : 2 ≤ B) :
    (∀ N P : ℂ[X], N ≠ 0 → P.natDegree = B → N.natDegree ≤ B-2 →
      (∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) →
      (nonnegativeCrossings N P).Finite ∧ (nonnegativeCrossings N P).ncard ≤ 2*B-3) ∧
    ∃ N : ℝ[X], N.eval 0 ≠ 0 ∧ N.natDegree ≤ B-2 ∧
      let S := nonnegativeCrossings (N.map Complex.ofRealHom) (X^B)
      S.Finite ∧ S.ncard = 2*B-3 ∧ ∀ b ∈ S, 0 < (b * (N.map Complex.ofRealHom).eval b / b^B).re :=
  ⟨boundary_crossing_bound B hB, boundary_crossing_attainment B hB⟩

end SchoenbergStarter.Crossing
