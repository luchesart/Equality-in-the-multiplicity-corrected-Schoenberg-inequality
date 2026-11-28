import SchoenbergStarter.ControlTriangle
import SchoenbergStarter.PolynomialClassification

/-! The stable regular triangle, before and after doubling the real polynomial root.
The support stays fixed while the corrected Schoenberg gap goes from zero to 9/64. -/
noncomputable section
open Polynomial SchoenbergStarter.ControlTriangle
namespace SchoenbergStarter.Audit.IsoperimetricTriangle

private def vertexPlus : ℂ := ⟨-1/4, Real.sqrt 3/4⟩
private def vertexMinus : ℂ := ⟨-1/4, -(Real.sqrt 3/4)⟩

private theorem vertex_sum : vertexPlus + vertexMinus = -(1/2) := by
  apply Complex.ext <;>
    norm_num [vertexPlus, vertexMinus, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem vertex_product : vertexPlus * vertexMinus = 1/4 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;> norm_num [vertexPlus, vertexMinus, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> nlinarith

private theorem projected_roots :
    polePolynomial.roots = (1/2 : ℂ) ::ₘ vertexPlus ::ₘ vertexMinus ::ₘ 0 := by
  let s : Multiset ℂ := (1/2 : ℂ) ::ₘ vertexPlus ::ₘ vertexMinus ::ₘ 0
  have hp : (s.map (fun a => X - C a)).prod = polePolynomial := by
    simp only [s, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one]
    apply Polynomial.funext
    intro z
    simp only [polePolynomial, eval_sub, eval_C, eval_X, eval_mul, eval_pow]
    linear_combination ((-z + 1/2) * z) * vertex_sum + (z-1/2) * vertex_product
  exact (congrArg Polynomial.roots hp).symm.trans (roots_multiset_prod_X_sub_C s)

private theorem doubled_roots :
    doubledPolynomial.roots = (1/2 : ℂ) ::ₘ (1/2 : ℂ) ::ₘ vertexPlus ::ₘ vertexMinus ::ₘ 0 := by
  have hne : polePolynomial ≠ 0 := by
    intro h
    have hp := congrArg (Polynomial.eval (0:ℂ)) h
    norm_num [polePolynomial] at hp
  rw [doubledPolynomial, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hne), roots_X_sub_C,
    projected_roots]
  rfl

/-- The unchanged support and the equality attained when all three roots are simple. -/
theorem same_support_and_equality :
    doubledPolynomial.roots.toFinset = polePolynomial.roots.toFinset ∧
    polynomialDeficit polePolynomial = polynomialCorrection polePolynomial := by
  constructor
  · classical
    simp [doubled_roots, projected_roots]
  · have hn : polePolynomial.natDegree = 3 := natDegree_X_pow_sub_C
    apply (polynomial_equality_iff _ (by omega)).mpr
    right
    refine ⟨3,1,0,1,1/8, by decide, by decide, by norm_num, by norm_num, ?_⟩
    simp [polePolynomial]

private theorem doubled_degree : doubledPolynomial.natDegree = 4 := by
  rw [← card_roots_complex, doubled_roots]
  simp

private theorem doubled_centroid : rootCentroid doubledPolynomial = 1/8 := by
  rw [rootCentroid,doubled_degree,doubled_roots]
  norm_num [Multiset.sum_cons, vertex_sum]

private theorem doubled_variance : rootVariance doubledPolynomial = 15/64 := by
  rw [rootVariance,doubled_centroid,doubled_roots,doubled_degree]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  norm_num [vertexPlus,vertexMinus,Multiset.sum_cons,Complex.normSq_apply,Complex.div_re,
    Complex.div_im]
  nlinarith

private theorem critical_positions :
    doubledPolynomial.derivative.roots = (1/2 : ℂ) ::ₘ splitPlus ::ₘ splitMinus ::ₘ 0 := by
  have hd : doubledPolynomial.derivative = C 4 * ((X-C (1/2))*splitNumerator) := by
    apply Polynomial.funext
    intro z
    simp [doubledPolynomial,polePolynomial,splitNumerator,derivative_mul,derivative_sub]
    ring
  have hn : splitNumerator ≠ 0 := by
    intro e
    have h := congrArg (eval (0:ℂ)) e
    norm_num [splitNumerator] at h
  rw [hd,roots_C_mul _ (by norm_num : (4:ℂ) ≠ 0),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),roots_X_sub_C,split_roots.1]
  rfl

private theorem width_deficit : polynomialDeficit doubledPolynomial = 9/64 := by
  rw [polynomialDeficit, doubled_degree, doubled_variance, critical_positions, doubled_centroid]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)
  norm_num [splitPlus, splitMinus, Multiset.sum_cons, Complex.normSq_apply, Complex.div_re,
    Complex.div_im]
  nlinarith

private theorem doubled_correction : polynomialCorrection doubledPolynomial = 0 := by
  classical
  have hn : doubledPolynomial.derivative.roots.Nodup := by
    rw [critical_positions]
    have h₁ : (1/2:ℂ) ≠ splitPlus := by
      intro e
      have hh := congrArg Complex.re e
      norm_num [splitPlus,Complex.div_re,Complex.normSq_apply] at hh
    have h₂ : (1/2:ℂ) ≠ splitMinus := by
      intro e
      have hh := congrArg Complex.re e
      norm_num [splitMinus,Complex.div_re,Complex.normSq_apply] at hh
    simp [one_div] at h₁ h₂
    simp [Multiset.nodup_cons,h₁,h₂,split_distinct]
  have hgen : (genuineCriticalRoots doubledPolynomial).Nodup :=
    hn.filter _
  unfold polynomialCorrection correction
  apply Finset.sum_eq_zero
  intro w hw
  have hcount := Multiset.nodup_iff_count_le_one.mp hgen w
  rw [Nat.sub_eq_zero_of_le hcount, Schoenberg.nearestSum_zero]

/-- Exact strictness for the very same three pole positions with changed residues. -/
theorem doubled_triangle_strict_gap :
    polynomialCorrection doubledPolynomial = 0 ∧ polynomialDeficit doubledPolynomial = 9/64 ∧
      polynomialDeficit doubledPolynomial - polynomialCorrection doubledPolynomial = 9/64 := by
  simp [width_deficit,doubled_correction]

end SchoenbergStarter.Audit.IsoperimetricTriangle
