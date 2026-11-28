import SchoenbergStarter.BoundaryDefinitions

/-! The nonboundary factor in Proposition 5.2 has exactly m simple roots, all
strictly inside the unit disk. -/
open Polynomial

namespace SchoenbergStarter.Boundary

@[simp] theorem trinomial_eval_zero (m k : ℕ) (hm : 2 ≤ m) :
    (trinomial m k).eval 0 = 1 := by
  simp [trinomial, show m ≠ 0 by omega]

theorem trinomial_natDegree (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    (trinomial m k).natDegree = m := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hhigh : (C (k : ℂ) * X ^ m).natDegree = m := by
    exact natDegree_C_mul_X_pow m (k : ℂ) hk0
  have hlow : (1 - X : ℂ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  unfold trinomial
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega : (1-X : ℂ[X]).natDegree <
    (C (k : ℂ) * X ^ m).natDegree), hhigh]

private theorem trinomial_equation {m k : ℕ} {z : ℂ} (hz : (trinomial m k).IsRoot z) :
    (k : ℂ) * z^m = z - 1 := by
  have he : 1-z+(k : ℂ)*z^m = 0 := by simpa [trinomial, IsRoot] using hz
  linear_combination he

private theorem trinomial_root_norm_lt_one {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k)
    {z : ℂ} (hz : (trinomial m k).IsRoot z) : ‖z‖ < 1 := by
  by_contra! hnorm
  have hpower : ‖z‖ ≤ ‖z‖ ^ m := by
    simpa only [pow_one] using (pow_le_pow_right₀ hnorm (show 1 ≤ m by omega))
  have hle : (k : ℝ) * ‖z‖ ^ m ≤ ‖z‖ + 1 := by
    calc
      _ = ‖(k : ℂ) * z^m‖ := by rw [norm_mul, norm_pow, Complex.norm_natCast]
      _ = ‖z - 1‖ := congrArg norm (trinomial_equation hz)
      _ ≤ _ := by simpa using (norm_sub_le z (1 : ℂ))
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hkr (pow_nonneg (norm_nonneg z) m)]

private theorem trinomial_derivative_ne_zero {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k)
    {z : ℂ} (hz : (trinomial m k).IsRoot z) : ¬ (trinomial m k).derivative.IsRoot z := by
  intro hd
  have hin := trinomial_root_norm_lt_one hm hk hz
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hroot := trinomial_equation hz
  rw [pow_succ] at hroot
  have hder : -1+(k : ℂ)*((n+1 : ℕ) : ℂ)*z^n = 0 := by
    simpa [trinomial, IsRoot, derivative_C_mul_X_pow, mul_assoc] using hd
  have hmul : (n : ℂ) * z = ((n+1 : ℕ) : ℂ) := by
    push_cast at hder ⊢
    linear_combination z * hder - ((n : ℂ) + 1) * hroot
  have hbad := congrArg norm hmul
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_succ] at hbad
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hin.le)]

/-- The m roots are distinct, each has multiplicity one and modulus less than one. -/
theorem trinomial_root_geometry (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    (trinomial m k).roots.toFinset.card = m ∧
    ∀ z : ℂ, (trinomial m k).IsRoot z →
      ‖z‖ < 1 ∧ (trinomial m k).rootMultiplicity z = 1 := by
  classical
  let A := trinomial m k
  have hdeg : A.natDegree = m := trinomial_natDegree m k hm hk
  have hA : A ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg; omega
  have hgeom (z : ℂ) (hz : A.IsRoot z) : ‖z‖ < 1 ∧ A.rootMultiplicity z = 1 := by
    refine ⟨trinomial_root_norm_lt_one hm hk hz, ?_⟩
    have hpos : 0 < A.rootMultiplicity z := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr ((mem_roots hA).mpr hz)
    have hle : A.rootMultiplicity z ≤ 1 := by
      by_contra! h
      exact trinomial_derivative_ne_zero hm hk hz ((one_lt_rootMultiplicity_iff_isRoot hA).mp h).2
    omega
  refine ⟨?_, hgeom⟩
  have hnodup : A.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_cases hz : z ∈ A.roots
    · rw [count_roots, (hgeom z ((mem_roots hA).mp hz)).2]
    · simp [Multiset.count_eq_zero.mpr hz]
  exact (Multiset.toFinset_card_of_nodup hnodup).trans ((splits_iff_card_roots.mp (IsAlgClosed.splits A)).trans hdeg)

end SchoenbergStarter.Boundary
