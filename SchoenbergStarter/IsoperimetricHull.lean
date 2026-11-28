import SchoenbergStarter.Isoperimetric
import SchoenbergStarter.PolygonOrder
import SchoenbergStarter.PolygonSharp

/-! # Isoperimetric equality for the convex hull of the roots

A boundary is specified by a closed counterclockwise list of distinct vertices
chosen from the roots. Its convex hull contains all the roots. Thus roots in
the interior or on a straight side are allowed, and both metric quantities in
the conclusion are computed from the same ordered hull. -/

noncomputable section
open scoped BigOperators
open Set Polynomial
namespace SchoenbergStarter.Isoperimetric
open PolygonMetric

/-- Geometric presentation of a counterclockwise hull of a noncollinear finite
support. All points lie to the left of every oriented edge. -/
structure HullBoundary (s : Finset ℂ) (q : ℕ) (v : ℕ → ℂ) : Prop where
  three_le : 3 ≤ q
  closed : v q = v 0
  distinct : Set.InjOn v (Finset.range q : Set ℕ)
  from_support : boundaryVertices q v ⊆ s
  encloses : (s : Set ℂ) ⊆ convexHull ℝ (boundaryVertices q v : Set ℂ)
  counterclockwise : ∀ j < q, ∀ z ∈ boundaryVertices q v,
    0 ≤ cross (v (j+1)-v j) (z-v j)

private theorem boundary_card {s q v} (b : HullBoundary s q v) :
    (boundaryVertices q v).card = q := by
  unfold boundaryVertices
  rw [Finset.card_image_of_injOn b.distinct, Finset.card_range]

private theorem hull_edges_ne {s q v} (b : HullBoundary s q v) (j : ℕ) (hj : j < q) :
    v (j+1) ≠ v j := by
  intro eq
  by_cases h : j+1 < q
  · have := b.distinct (Finset.mem_range.mpr h) (Finset.mem_range.mpr hj) eq
    omega
  · have he : j+1 = q := by omega
    rw [he,b.closed] at eq
    have hz := b.distinct (Finset.mem_range.mpr (show 0 < q by have := b.three_le; omega))
      (Finset.mem_range.mpr hj) eq
    have := b.three_le
    omega

private theorem constant_pos {k : ℕ} (hk : 3 ≤ k) : 0 < polygonConstant k := by
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) := by linarith
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos Real.pi_pos hpos)
    (show Real.pi/k < Real.pi/2 from (div_lt_iff₀ hpos).mpr (by nlinarith [Real.pi_pos]))
  exact mul_pos (mul_pos (by norm_num) hpos) ht

private theorem noncollinear_card (s : Finset ℂ)
    (hline : ¬ SourceLine (fun z : ↥s => (z : ℂ))) : 3 ≤ s.card := by
  classical
  by_contra! h
  apply hline
  by_cases h₁ : s.card ≤ 1
  · obtain ⟨x,hx⟩ := Finset.card_le_one_iff_subset_singleton.mp h₁
    refine ⟨x,1,one_ne_zero,fun z => ⟨0,?_⟩⟩
    have hz := Finset.mem_singleton.mp (hx z.property)
    simpa using hz
  · obtain ⟨x,y,hxy,hs⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
    refine ⟨x,y-x,sub_ne_zero.mpr hxy.symm,fun z => ?_⟩
    have hmem (a : ℂ) (ha : a ∈ s) : a = x ∨ a = y := by
      rw [hs] at ha
      simpa using ha
    rcases hmem z z.property with hx|hy
    · exact ⟨0,by simp [hx]⟩
    · exact ⟨1,by simp [hy]⟩

/-- The number in the sharp coefficient is the number of *roots*, which can
exceed the number of vertices on the hull. Equality forces the two to agree. -/
theorem support_hull_equality_iff {s : Finset ℂ} {q : ℕ} {v : ℕ → ℂ}
    (b : HullBoundary s q v) :
    RegularSupport s ↔
      orderedPerimeter q v ^ 2 = polygonConstant s.card * signedArea q v := by
  classical
  have hq : 3 ≤ q := b.three_le
  have hqK : q ≤ s.card := (boundary_card b).symm ▸ Finset.card_le_card b.from_support
  have hside (j : ℕ) (hj : j < q) : 0 < ‖v (j+1)-v j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hull_edges_ne b j hj))
  have hB := PolygonInequality.closed_iso_bound hq v b.closed hside
  change polygonConstant q * signedArea q v ≤ orderedPerimeter q v ^ 2 at hB
  constructor
  · intro h
    have eqS := regular_hull_vertices h b.from_support b.encloses
    have hK : s.card = q := eqS ▸ boundary_card b
    have hc : ∃ w B : ℂ, B ≠ 0 ∧ ∀ z ∈ s, (z-w)^q = B := by
      simpa only [← hK] using h
    have hr := (commonPower_iff_regularBoundary (by omega : q ≠ 0) s hK).mp hc
    rw [hK]
    exact regular_hull_order_equality hq v b.closed (hull_edges_ne b) b.counterclockwise (eqS ▸ hr)
  · intro eq
    have hp : 0 < orderedPerimeter q v := by
      unfold orderedPerimeter
      apply Finset.sum_pos
      · intro j hj; exact hside j (Finset.mem_range.mp hj)
      · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hS : 0 < signedArea q v := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (constant_pos (show 3 ≤ s.card by omega)).le h
      nlinarith [sq_pos_of_pos hp]
    have hK : q = s.card := by
      by_contra hn
      have strict := mul_lt_mul_of_pos_right (polygonConstant_strict hq (lt_of_le_of_ne hqK hn)) hS
      linarith
    have eqS : boundaryVertices q v = s :=
      Finset.eq_of_subset_of_card_le b.from_support (by rw [boundary_card b,hK])
    have hqeq : orderedPerimeter q v ^ 2 = polygonConstant q * signedArea q v := hK ▸ eq
    obtain ⟨w,a,ha,hv⟩ := (closed_iso_equality_iff_regularVertex hq v b.closed hside).mp hqeq
    refine ⟨w, a^q, pow_ne_zero _ ha,?_⟩
    intro z hz
    rw [← eqS] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    rw [← hK,hv i (Finset.mem_range.mp hi).le]
    exact regularVertex_common_power (by omega) w a i

/-- The stated equivalence for any ordered convex hull of the polynomial roots,
with actual perimeter, shoelace area, and algebraic multiplicities. -/
theorem polynomial_hull_equality_iff (p : ℂ[X]) {q : ℕ} {v : ℕ → ℂ}
    (hline : ¬ SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ)))
    (b : HullBoundary p.roots.toFinset q v) :
    polynomialDeficit p = polynomialCorrection p ↔
      orderedPerimeter q v ^ 2 = polygonConstant p.roots.toFinset.card * signedArea q v ∧
        UniformMultiplicity p := by
  have hk := noncollinear_card p.roots.toFinset hline
  have hn := p.roots.toFinset_card_le
  rw [card_roots_complex] at hn
  rw [polynomial_noncollinear_support_iff p (by omega) hk hline,
    support_hull_equality_iff b]

/-- Unconditional polynomial endpoint: the caller supplies the noncollinear
polynomial alone. At equality a counterclockwise hull traversal is constructed;
conversely any sharp traversal certifies the geometric alternative. -/
theorem polynomial_isoperimetric_iff (p : ℂ[X])
    (hline : ¬ SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ))) :
    polynomialDeficit p = polynomialCorrection p ↔
      UniformMultiplicity p ∧ ∃ (q : ℕ) (v : ℕ → ℂ),
        HullBoundary p.roots.toFinset q v ∧
        orderedPerimeter q v ^ 2 = polygonConstant p.roots.toFinset.card * signedArea q v := by
  classical
  have hk := noncollinear_card p.roots.toFinset hline
  constructor
  · intro e
    have hn := p.roots.toFinset_card_le
    rw [card_roots_complex] at hn
    obtain ⟨hs,hm⟩ := (polynomial_noncollinear_support_iff p (by omega) hk hline).mp e
    obtain ⟨w,a,ha,hset⟩ := (commonPower_iff_regularBoundary (by omega) p.roots.toFinset rfl).mp hs
    let K := p.roots.toFinset.card
    refine ⟨hm,K,regularVertex K w a,?_, regularPolygon_metric_equality hk w a⟩
    refine ⟨hk,regularVertex_closes (by omega : K ≠ 0) w a,
      regularVertex_injOn (by omega : K ≠ 0) w a ha,?_,?_,regular_support_left hk w a⟩
    · exact hset.ge
    · exact hset ▸ subset_convexHull ℝ _
  · rintro ⟨hm,q,v,b,h⟩
    exact (polynomial_hull_equality_iff p hline b).mpr ⟨h,hm⟩

end SchoenbergStarter.Isoperimetric
