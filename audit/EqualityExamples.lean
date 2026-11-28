import SchoenbergStarter.PolynomialClassification

/-! End-to-end regressions for both geometric families in the polynomial equality classification. -/
noncomputable section
open Polynomial
namespace SchoenbergStarter.Audit

/-- Translated equilateral triangle with radius two, multiplicity two at every
vertex, and leading coefficient seven. -/
theorem shifted_repeated_triangle_equality :
    let p : ℂ[X] := C 7 * ((X - C Complex.I) ^ 3 - C 8) ^ 2
    polynomialDeficit p = polynomialCorrection p := by
  let p : ℂ[X] := C 7 * ((X - C Complex.I) ^ 3 - C 8) ^ 2
  have hn : 2 ≤ p.natDegree := by
    simp [p, natDegree_C_mul (by norm_num : (7 : ℂ) ≠ 0), natDegree_pow, natDegree_sub_C]
  exact (polynomial_equality_iff p hn).mpr
    (Or.inr ⟨3, 2, Complex.I, 7, 8, by decide, by decide, by norm_num, by norm_num, rfl⟩)

/-- Distinct real roots zero and three of unequal multiplicities two and one.
The derivative has one genuine critical position, and its contribution is zero. -/
theorem unequal_real_multiplicities_equality :
    let p : ℂ[X] := X ^ 2 * (X - C 3)
    polynomialDeficit p = polynomialCorrection p ∧ polynomialCorrection p = 0 := by
  classical
  let p : ℂ[X] := X ^ 2 * (X - C 3)
  have hx : (X : ℂ[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  have hl : (X - C (3 : ℂ)) ≠ 0 := X_sub_C_ne_zero _
  have hn : 2 ≤ p.natDegree := by
    simp [p, natDegree_mul hx hl, natDegree_pow]
  have hline : SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ)) := by
    refine ⟨0, 1, one_ne_zero, ?_⟩
    intro z
    have hz := isRoot_of_mem_roots (Multiset.mem_toFinset.mp z.property)
    replace hz : (z : ℂ) = 0 ∨ (z : ℂ) = 3 := by
      simpa [Polynomial.IsRoot, p, mul_eq_zero, sub_eq_zero] using hz
    rcases hz with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨3, by simp [h]⟩
  refine ⟨(polynomial_equality_iff p hn).mpr (Or.inl hline), ?_⟩
  have hd : p.derivative = C 3 * (X * (X - C 2)) := by
    simp [p, derivative_mul, derivative_pow, map_ofNat]
    ring
  have hdroots : p.derivative.roots = {0, 2} := by
    rw [hd, roots_C_mul _ (by norm_num : (3 : ℂ) ≠ 0),
      roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)), roots_X, roots_X_sub_C]
    rfl
  have hg : genuineCriticalRoots p = {2} := by
    unfold genuineCriticalRoots
    rw [hdroots]
    norm_num [p, Multiset.filter_cons]
  change polynomialCorrection p = 0
  unfold polynomialCorrection
  rw [hg]
  simp [correction]

end SchoenbergStarter.Audit
