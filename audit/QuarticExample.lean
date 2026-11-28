import audit.QuarticData
import SchoenbergStarter.RadialPolynomial

/-! Section 4. The tie at the nearest roots leaves an exact gap of one. -/
noncomputable section
open Polynomial

namespace SchoenbergStarter.Audit

private theorem support_cases (a : ↥quartic.roots.toFinset) :
    (a : ℂ) = 3 ∨ (a : ℂ) = quarticPlus ∨ (a : ℂ) = quarticMinus := by
  have ha := Multiset.mem_toFinset.mp a.property
  simpa [quartic_roots] using ha

private def nearNode : ↥quartic.roots.toFinset :=
  ⟨quarticPlus, by simp [quartic_roots]⟩

private def farNode : ↥quartic.roots.toFinset :=
  ⟨3, by simp [quartic_roots]⟩

private theorem norms (a : ↥quartic.roots.toFinset) :
    Complex.normSq (a : ℂ) = 3 ∨ Complex.normSq (a : ℂ) = 9 := by
  rcases support_cases a with h | h | h
  · right
    rw [h]
    norm_num
  · exact Or.inl (h ▸ quarticPlus_normSq)
  · exact Or.inl (h ▸ quarticMinus_normSq)

private theorem near_square : Complex.normSq (nearNode : ℂ) = 3 := quarticPlus_normSq

private theorem quartic_pair_distinct : quarticPlus ≠ quarticMinus := by
  intro h
  have hi := congrArg Complex.im h
  change Real.sqrt 2 = -Real.sqrt 2 at hi
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

theorem quartic_correction : polynomialCorrection quartic = 3 := by
  classical
  letI : Nonempty ↥quartic.roots.toFinset := ⟨nearNode⟩
  let d (a : ↥quartic.roots.toFinset) := Complex.normSq (a : ℂ)
  have hd (a) : 3 ≤ d a := by rcases norms a with h | h <;> dsimp [d] <;> linarith
  obtain ⟨s, hs, he, hmin⟩ := Schoenberg.nearestSum_spec 1 d Fintype.card_pos
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
  have hu := hmin {nearNode} (by simp)
  simp only [Finset.sum_singleton] at he hu
  have hnearest : Schoenberg.nearestSum 1 d = 3 :=
    le_antisymm (hu.trans_eq near_square) (he.symm ▸ hd a)
  simpa [polynomialCorrection, quartic_genuine, correction, d] using hnearest

/-- The least relative multiplicity is one quarter, attained at either nearest root.
The nearest and farthest radii at the double genuine position are sqrt(3) and 3. -/
theorem quartic_radial_data (hd : 0 < quartic.natDegree) :
    minimumRelativeMultiplicity quartic hd = 1/4 ∧
      nearestRootDistance quartic hd 0 = Real.sqrt 3 ∧ farthestRootDistance quartic hd 0 = 3 := by
  classical
  letI : Nonempty ↥quartic.roots.toFinset := ⟨nearNode⟩
  let t (a : ↥quartic.roots.toFinset) := (quartic.roots.count (a : ℂ) : ℝ) / quartic.natDegree
  let d (a : ↥quartic.roots.toFinset) := ‖(a : ℂ) - 0‖
  change radialMin t = _ ∧ radialMin d = _ ∧ radialMax d = _
  have hne3 : quarticPlus ≠ (3 : ℂ) := by
    intro he
    have h := quarticPlus_normSq
    rw [he] at h
    norm_num at h
  have hnearweight : t nearNode = 1/4 := by
    change ((quartic.roots.count quarticPlus : ℕ) : ℝ) / quartic.natDegree = _
    norm_num [quartic_degree, quartic_roots, Multiset.count_cons, quartic_pair_distinct, hne3, Ne.symm quartic_pair_distinct, Ne.symm hne3]
  have ht (a : ↥quartic.roots.toFinset) : 1/4 ≤ t a := by
    have ha : (1 : ℕ) ≤ quartic.roots.count (a : ℂ) :=
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp a.property)
    have har : (1 : ℝ) ≤ quartic.roots.count (a : ℂ) := by exact_mod_cast ha
    dsimp only [t]
    rw [quartic_degree]
    exact div_le_div_of_nonneg_right har (by norm_num)
  have hnear : d nearNode = Real.sqrt 3 := by
    change ‖(nearNode : ℂ) - 0‖ = _
    rw [sub_zero, Complex.norm_def, near_square]
  have hfar : d farNode = 3 := by
    change ‖(3 : ℂ) - 0‖ = _
    norm_num
  have hd3 : Real.sqrt 3 ≤ 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hb (a : ↥quartic.roots.toFinset) : Real.sqrt 3 ≤ d a ∧ d a ≤ 3 := by
    change Real.sqrt 3 ≤ ‖(a : ℂ) - 0‖ ∧ ‖(a : ℂ) - 0‖ ≤ 3
    rw [sub_zero, Complex.norm_def]
    rcases norms a with h | h
    · rw [h]
      exact ⟨le_rfl,hd3⟩
    · rw [h, show Real.sqrt 9 = 3 by norm_num]
      exact ⟨hd3,le_rfl⟩
  obtain ⟨a, ha⟩ := radialMin_attained t
  obtain ⟨b, hbmin⟩ := radialMin_attained d
  obtain ⟨c, hcmax⟩ := radialMax_attained d
  exact ⟨le_antisymm ((radialMin_le t nearNode).trans_eq hnearweight) (ha.symm ▸ ht a),
    le_antisymm ((radialMin_le d nearNode).trans_eq hnear) (hbmin.symm ▸ (hb b).1),
    le_antisymm (hcmax.symm ▸ (hb c).2) (hfar ▸ le_radialMax d farNode)⟩

/-- Exactly the two distinct nonreal roots attain the minimum distance to zero. -/
theorem quartic_nearest_tie (hd : 0 < quartic.natDegree) :
    quarticPlus ≠ quarticMinus ∧ ∀ z : ℂ,
      (z ∈ quartic.roots ∧ ‖z - 0‖ = nearestRootDistance quartic hd 0) ↔
        z = quarticPlus ∨ z = quarticMinus := by
  refine ⟨quartic_pair_distinct, fun z => ?_⟩
  rw [(quartic_radial_data hd).2.1, sub_zero]
  constructor
  · rintro ⟨hr, hdistance⟩
    rcases support_cases ⟨z, Multiset.mem_toFinset.mpr hr⟩ with h | h | h
    · change z = 3 at h
      rw [h, Complex.norm_ofNat] at hdistance
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨by simp [quartic_roots], (Complex.norm_def _).trans (congrArg Real.sqrt quarticPlus_normSq)⟩
    · exact ⟨by simp [quartic_roots], (Complex.norm_def _).trans (congrArg Real.sqrt quarticMinus_normSq)⟩

/-- The right-hand side of the radial estimate is exactly 1/6 for the quartic. -/
theorem quartic_radial_term (hd : 0 < quartic.natDegree) :
    minimumRelativeMultiplicity quartic hd *
      (nearestRootDistance quartic hd 0 / farthestRootDistance quartic hd 0)^4 *
      (farthestRootDistance quartic hd 0 ^ 2 - nearestRootDistance quartic hd 0 ^ 2) = 1/6 := by
  obtain ⟨ht,hn,hf⟩ := quartic_radial_data hd
  rw [ht, hn, hf, div_pow, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
    Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
  norm_num

/-- The two closest roots tie, although the corrected inequality is strict. -/
theorem quartic_exact_gap : polynomialDeficit quartic = 4 ∧ polynomialCorrection quartic = 3 ∧
    polynomialDeficit quartic - polynomialCorrection quartic = 1 := by
  rw [quartic_deficit, quartic_correction]
  norm_num

end SchoenbergStarter.Audit
