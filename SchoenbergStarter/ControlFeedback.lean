import SchoenbergStarter.BoundaryCrossingCount
import audit.CrossingExample

/-! Positive scalar feedback for the loop transfer function `G(z) = z N(z)/P(z)`.
The closed-loop transfer has numerator `z N(z)` and denominator `P(z) - g z N(z)`.
The pole predicate requires a nonzero numerator at the location. -/

noncomputable section

open Polynomial Complex
open scoped ComplexConjugate

namespace SchoenbergStarter.Control

/-- A zero of the feedback denominator at which the numerator does not vanish. -/
def poleAtGain (N P : ℂ[X]) (g : ℝ) (b : ℂ) : Prop :=
  (P - C (g : ℂ) * (X * N)).IsRoot b ∧ (X * N).eval b ≠ 0

/-- When the open-loop denominator does not vanish, a positive gain produces a
closed-loop pole precisely at loop transfer value `1/g`. -/
theorem poleAtGain_iff (N P : ℂ[X]) (g : ℝ) (hg : 0 < g) (b : ℂ)
    (hP : P.eval b ≠ 0) :
    poleAtGain N P g b ↔ b * N.eval b / P.eval b = ((g⁻¹ : ℝ) : ℂ) := by
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  simp only [poleAtGain, Polynomial.IsRoot, eval_sub, eval_mul, eval_C, eval_X,
    Complex.ofReal_inv]
  constructor
  · rintro ⟨hz, _⟩
    apply (div_eq_iff hP).2
    rw [sub_eq_zero.mp hz]
    field_simp
  · intro h
    rw [(div_eq_iff hP).1 h]
    constructor
    · field_simp
      simp
    · exact mul_ne_zero (inv_ne_zero hgc) hP

/-- Distinct unit-circle pole locations attained as the positive gain varies. -/
def positiveGainLocations (N P : ℂ[X]) : Set ℂ :=
  {b | ‖b‖ = 1 ∧ ∃ g : ℝ, 0 < g ∧ poleAtGain N P g b}

/-- On the unit circle away from an open-loop pole, the gain exists exactly
on the strictly positive real ray. -/
theorem mem_positiveGainLocations_iff (N P : ℂ[X]) (b : ℂ) (hP : P.eval b ≠ 0) :
    b ∈ positiveGainLocations N P ↔
      ‖b‖ = 1 ∧ (b * N.eval b / P.eval b).im = 0 ∧
        0 < (b * N.eval b / P.eval b).re := by
  constructor
  · rintro ⟨hu, g, hg, hp⟩
    rw [(poleAtGain_iff N P g hg b hP).1 hp]
    exact ⟨hu, Complex.ofReal_im _, inv_pos.mpr hg⟩
  · rintro ⟨hu, hi, hr⟩
    let g := (b * N.eval b / P.eval b).re⁻¹
    have hg : 0 < g := inv_pos.mpr hr
    refine ⟨hu, g, hg, (poleAtGain_iff N P g hg b hP).2 ?_⟩
    simp only [g, inv_inv]
    apply Complex.ext
    · simp
    · simpa using hi


/-- Strict properness of the loop transfer preserves the characteristic degree
under every real gain, so the denominator is always a genuine polynomial. -/
theorem feedback_denominator_degree (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X])
    (hP : P.natDegree = B) (hN : N.natDegree ≤ B-2) (g : ℝ) :
    (P - C (g : ℂ) * (X*N)).natDegree = B := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, hP]
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt (natDegree_mul_le)
  rw [natDegree_X, hP]
  omega

/-- The sharp gain-dependent boundary count, including a real extremizer for
each degree and the nonvanishing needed to exclude cancelled poles. -/
theorem sharp_positive_feedback_count (B : ℕ) (hB : 2 ≤ B) :
    (∀ N P : ℂ[X], N ≠ 0 → P.natDegree = B → N.natDegree ≤ B-2 →
      (∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) →
      (positiveGainLocations N P).Finite ∧ (positiveGainLocations N P).ncard ≤ 2*B-3) ∧
    ∃ N : ℝ[X], N.eval 0 ≠ 0 ∧ N.natDegree ≤ B-2 ∧
      (positiveGainLocations (N.map Complex.ofRealHom) (X^B)).Finite ∧
      (positiveGainLocations (N.map Complex.ofRealHom) (X^B)).ncard = 2*B-3 := by
  constructor
  · intro N P hN hd hdeg hstable
    obtain ⟨hfin, hbound⟩ := Crossing.boundary_crossing_bound B hB N P hN hd hdeg hstable
    have sub : positiveGainLocations N P ⊆ Crossing.nonnegativeCrossings N P := by
      intro b hb
      have hPb : P.eval b ≠ 0 := fun hz => (hstable b hz).ne hb.1
      obtain ⟨hu, hi, hr⟩ := (mem_positiveGainLocations_iff N P b hPb).1 hb
      exact ⟨hu, hi, hr.le⟩
    exact ⟨hfin.subset sub, (Set.ncard_le_ncard sub hfin).trans hbound⟩
  · obtain ⟨N,hN,hdeg,hfin,hcard,hpos⟩ := Crossing.boundary_crossing_attainment B hB
    let M := N.map Complex.ofRealHom
    have hne (b : ℂ) (hu : ‖b‖ = 1) : (X^B : ℂ[X]).eval b ≠ 0 := by
      have hb : b ≠ 0 := fun h => by simp [h] at hu
      simpa using pow_ne_zero B hb
    have heq : positiveGainLocations M (X^B) = Crossing.nonnegativeCrossings M (X^B) := by
      ext b
      constructor
      · intro hb
        obtain ⟨hu, hi, hr⟩ := (mem_positiveGainLocations_iff M (X^B) b (hne b hb.1)).1 hb
        exact ⟨hu, hi, hr.le⟩
      · intro hb
        apply (mem_positiveGainLocations_iff M (X^B) b (hne b hb.1)).2
        exact ⟨hb.1, hb.2.1, by simpa only [eval_pow, eval_X, M] using hpos b hb⟩
    exact ⟨N, hN, hdeg, heq.symm ▸ hfin, heq.symm ▸ hcard⟩

/-- In the degree-three example, the real unit pole is reached at gain four,
and both distinct nonreal unit poles are reached at gain two. -/
theorem feedback_gains_three :
    let N : ℂ[X] := C (3/4) * X - C (1/2)
    let P : ℂ[X] := X^3
    let u : ℂ := (3 + I * (Real.sqrt 7 : ℂ)) / 4
    poleAtGain N P 4 1 ∧ ‖u‖ = 1 ∧ ‖conj u‖ = 1 ∧
      u ≠ conj u ∧ u ≠ 1 ∧ conj u ≠ 1 ∧
      poleAtGain N P 2 u ∧ poleAtGain N P 2 (conj u) := by
  let N : ℂ[X] := C (3/4) * X - C (1/2)
  let P : ℂ[X] := X^3
  let u : ℂ := (3 + I * (Real.sqrt 7 : ℂ)) / 4
  obtain ⟨h1, _, hu, hv, huv, hu1, hv1, hfu, hfv⟩ := Audit.boundary_crossing_three
  have hP (b : ℂ) (hb : ‖b‖ = 1) : P.eval b ≠ 0 := by
    have h : b ≠ 0 := fun hz => by simp [hz] at hb
    simpa [P] using pow_ne_zero 3 h
  refine ⟨(poleAtGain_iff N P 4 (by norm_num) 1 (hP 1 (by simp))).2 ?_, hu, hv,
    huv, hu1, hv1, (poleAtGain_iff N P 2 (by norm_num) u (hP u hu)).2 ?_,
    (poleAtGain_iff N P 2 (by norm_num) (conj u) (hP _ hv)).2 ?_⟩
  · convert h1 using 1
    norm_num
  · convert hfu using 1
    norm_num
  · convert hfv using 1
    norm_num

end SchoenbergStarter.Control
