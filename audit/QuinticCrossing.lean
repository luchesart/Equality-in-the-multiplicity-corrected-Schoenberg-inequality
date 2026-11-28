import SchoenbergStarter.CriticalCenter

/-! Section 4: two genuine double critical positions prevent equality. -/
open Polynomial
namespace SchoenbergStarter.Audit

noncomputable def quintic : ℂ[X] := X^5 - C (10/3 : ℂ) * X^3 + C 5 * X

/-- The quintic has five simple roots; its only critical positions are ±1,
both double and outside the root set. -/
theorem quintic_data :
    quintic.natDegree = 5 ∧
    quintic.derivative = C 5 * (X^2 - 1)^2 ∧
    quintic.eval 1 = 8/3 ∧ quintic.eval (-1) = -(8/3) ∧
    quintic.derivative.roots = 2 • ({(1 : ℂ), -1} : Multiset ℂ) ∧
    quintic.roots.toFinset.card = 5 ∧
    ∀ z ∈ quintic.roots, quintic.rootMultiplicity z = 1 := by
  classical
  have hdeg : quintic.natDegree = 5 := by
    unfold quintic
    compute_degree <;> norm_num
  have hp0 : quintic ≠ 0 := fun h => by simp [h] at hdeg
  have hd : quintic.derivative = C 5 * (X^2 - 1)^2 := by
    simp [quintic, derivative_mul, derivative_pow, map_ofNat]
    have hc : (C (10 / 3 : ℂ) : ℂ[X]) * 3 = 10 := by
      rw [← map_ofNat C 3, ← map_mul]
      norm_num [map_ofNat]
    linear_combination -X^2 * hc
  have hplus : quintic.eval 1 = 8/3 := by norm_num [quintic]
  have hminus : quintic.eval (-1) = -(8/3) := by norm_num [quintic]
  have hroots : quintic.derivative.roots = 2 • ({(1 : ℂ), -1} : Multiset ℂ) := by
    rw [hd, roots_C_mul _ (by norm_num : (5 : ℂ) ≠ 0), roots_pow]
    have fac : (X^2 - 1 : ℂ[X]) = (X - C 1) * (X - C (-1)) := by simp; ring
    rw [fac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hsimple : ∀ z ∈ quintic.roots, quintic.rootMultiplicity z = 1 := by
    intro z hz
    have hpos : 0 < quintic.rootMultiplicity z := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hz
    by_contra h
    have hdroot := ((one_lt_rootMultiplicity_iff_isRoot hp0).mp (by omega : 1 < quintic.rootMultiplicity z)).2
    have hd0 : quintic.derivative ≠ 0 := by
      intro he
      have hcard := congrArg Multiset.card hroots
      simp [he] at hcard
    have hz' := (mem_roots hd0).mpr hdroot
    rw [hroots] at hz'
    have hpm : z = 1 ∨ z = -1 := by simpa using hz'
    have he := isRoot_of_mem_roots hz
    rcases hpm with rfl | rfl
    · exact (by norm_num [IsRoot,hplus] : ¬quintic.IsRoot 1) he
    · exact (by norm_num [IsRoot,hminus] : ¬quintic.IsRoot (-1)) he
  have hnodup : quintic.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_cases hz : z ∈ quintic.roots
    · rw [count_roots, hsimple z hz]
    · simp [Multiset.count_eq_zero.mpr hz]
  exact ⟨hdeg, hd, hplus, hminus, hroots, (Multiset.toFinset_card_of_nodup hnodup).trans
    ((splits_iff_card_roots.mp (IsAlgClosed.splits quintic)).trans hdeg), hsimple⟩

/-- The two repeated positions force strictness without computing the roots. -/
theorem quintic_strict : polynomialCorrection quintic < polynomialDeficit quintic := by
  obtain ⟨hdeg, _, hp, hm, hr, _, _⟩ := quintic_data
  apply polynomial_strict_of_two_multiple_positions quintic (by omega) 1 (-1)
    (by rw [hp]; norm_num) (by rw [hm]; norm_num) _ _ (by norm_num)
  all_goals
    rw [← count_roots, hr, Multiset.count_nsmul]
    norm_num

end SchoenbergStarter.Audit
