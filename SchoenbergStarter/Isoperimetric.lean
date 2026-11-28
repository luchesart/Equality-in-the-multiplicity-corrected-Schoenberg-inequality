import SchoenbergStarter.PolynomialClassification
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # From corrected equality to the polygonal isoperimetric criterion -/

noncomputable section
open scoped BigOperators
open Set Polynomial PolynomialGeometry

namespace SchoenbergStarter.Isoperimetric

/-- The sharp coefficient in the planar polygonal isoperimetric inequality. -/
def polygonConstant (k : ℕ) : ℝ := 4 * k * Real.tan (Real.pi / k)

private theorem tan_div_strictMono :
    StrictMonoOn (fun x : ℝ => Real.tan x / x) (Ioo 0 (Real.pi / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    have hcos := Real.cos_pos_of_mem_Ioo (show x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
    exact ((Real.hasDerivAt_tan hcos.ne').div (hasDerivAt_id x) hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    have hcos := Real.cos_pos_of_mem_Ioo (show x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
    rw [show deriv (fun y : ℝ => Real.tan y / y) x =
      ((1 / Real.cos x ^ 2) * x - Real.tan x * 1) / x ^ 2 from
      ((Real.hasDerivAt_tan hcos.ne').div (hasDerivAt_id x) hx.1.ne').deriv]
    apply div_pos _ (sq_pos_of_pos hx.1)
    rw [Real.tan_eq_sin_div_cos]
    have hs := Real.sin_lt (show 0 < 2*x by linarith [hx.1])
    rw [Real.sin_two_mul] at hs
    field_simp [hcos.ne']
    nlinarith

/-- A non-extreme source strictly lowers the coefficient for the total number of sources. -/
theorem polygonConstant_strict {q k : ℕ} (hq : 3 ≤ q) (hqk : q < k) :
    polygonConstant k < polygonConstant q := by
  have hrq : (2 : ℝ) < q := by exact_mod_cast (show 2 < q by omega)
  have hrk : (q : ℝ) < k := by exact_mod_cast hqk
  have hq0 : (0 : ℝ) < q := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hx (s : ℝ) (hs : 2 < s) : Real.pi/s ∈ Ioo 0 (Real.pi/2) :=
    ⟨div_pos Real.pi_pos (by linarith), div_lt_div_of_pos_left Real.pi_pos (by norm_num) hs⟩
  have h := tan_div_strictMono (hx k (by linarith)) (hx q hrq)
    (div_lt_div_of_pos_left Real.pi_pos hq0 hrk)
  have h' := (div_lt_div_iff₀ (div_pos Real.pi_pos hk0) (div_pos Real.pi_pos hq0)).mp h
  unfold polygonConstant
  field_simp at h'
  nlinarith [Real.pi_pos]

/-- The regularity predicate for a set of distinct complex roots; the exponent is
the actual cardinality of the support. The common power is nonzero. -/
def RegularSupport (s : Finset ℂ) : Prop :=
  ∃ w B : ℂ, B ≠ 0 ∧ ∀ z ∈ s, (z - w) ^ s.card = B

/-- Equal algebraic multiplicities at all distinct roots of the input. -/
def UniformMultiplicity (p : ℂ[X]) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z ∈ p.roots.toFinset, p.roots.count z = m

private theorem binomial_support {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (w A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) :
    let p : ℂ[X] := C A * ((X-C w)^k-C B)^m
    RegularSupport p.roots.toFinset ∧ UniformMultiplicity p := by
  classical
  let q : ℂ[X] := (X-C w)^k-C B
  have hk0 : k ≠ 0 := by omega
  have hq : q.Monic := by simpa [q] using (monic_X_pow_sub_C B hk0).comp_X_sub_C w
  have hpow (z : ℂ) (hz : z ∈ q.roots) : (z-w)^k = B := by
    apply sub_eq_zero.mp
    simpa [q, Polynomial.IsRoot] using isRoot_of_mem_roots hz
  have hsep : q.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_contra! h
    have hz : z ∈ q.roots := Multiset.count_pos.mp (by omega)
    have hzw : z ≠ w := fun e => by simpa [e,hk0,hB.symm] using hpow z hz
    have hmz : 1 < q.rootMultiplicity z := by simpa only [count_roots] using h
    have hd := ((one_lt_rootMultiplicity_iff_isRoot hq.ne_zero).mp hmz).2
    have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    simp [q, Polynomial.IsRoot, derivative_pow, hkc, sub_ne_zero.mpr hzw] at hd
  have hroots : (C A * q ^ m).roots = m • q.roots := by rw [roots_C_mul _ hA, roots_pow]
  have hset : (C A * q ^ m).roots.toFinset = q.roots.toFinset := by
    ext z
    simp [hroots, hm.ne']
  have hcard : q.roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hsep, card_roots_complex]
    simp [q,natDegree_sub_C,natDegree_pow]
  change RegularSupport (C A*q^m).roots.toFinset ∧ UniformMultiplicity (C A*q^m)
  constructor
  · rw [hset]
    refine ⟨w,B,hB,fun z hz => ?_⟩
    rw [hcard]; exact hpow z (Multiset.mem_toFinset.mp hz)
  · refine ⟨m,hm,fun z hz => ?_⟩
    rw [hset] at hz
    have hcount := (Multiset.nodup_iff_count_le_one.mp hsep) z
    have hpos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
    rw [hroots, Multiset.count_nsmul, show q.roots.count z = 1 by omega]
    simp

/-- Noncollinear polynomial equality in terms of predicates on its actual finite
support and root counts, without asking the caller to provide a factorization. -/
theorem polynomial_noncollinear_support_iff (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hk : 3 ≤ p.roots.toFinset.card)
    (hline : ¬ SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ))) :
    polynomialDeficit p = polynomialCorrection p ↔
      RegularSupport p.roots.toFinset ∧ UniformMultiplicity p := by
  classical
  rw [polynomial_equality_iff p hn,or_iff_right hline]
  constructor
  · rintro ⟨k,m,w,A,B,hk',hm,hA,hB,hp⟩
    subst p
    exact binomial_support (k := k) (m := m) hk' hm w A B hA hB
  · rintro ⟨⟨w,B,hB,hshape⟩,m,hm,hcount⟩
    obtain ⟨d,e,_,_,hp⟩ := exists_root_enumeration p (by omega)
    let α : Fin (d+1) → ℂ := fun i => e i
    have hα : Function.Injective α := Subtype.val_injective.comp e.injective
    have hK : d+1 = p.roots.toFinset.card := by simpa using Fintype.card_congr e
    have hm' : (fun i => p.roots.count (α i)) = fun _ => m := funext fun i => hcount _ (e i).2
    change p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ α (fun i => p.roots.count (α i)) at hp
    rw [hm'] at hp
    refine ⟨d+1,m,w,p.leadingCoeff,B,by omega,hm,leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hn),hB,?_⟩
    exact hp.trans (polygon_factorization_of_common_power α hα w B p.leadingCoeff (by omega)
      (fun i => hK ▸ hshape _ (e i).2))

/-- All points on one such regular support have the same distance to its centre. -/
private theorem same_radius {s : Finset ℂ} (hs : s.card ≠ 0) {w B : ℂ}
    (h : ∀ z ∈ s, (z-w)^s.card = B) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖x-w‖ = ‖y-w‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hs).mp <| by
    rw [← norm_pow, ← norm_pow, h x hx, h y hy]

/-- No point on the common circle can be hidden inside the hull of the other
points. A supporting linear functional separates the point from all the others. -/
theorem regular_hull_vertices {s v : Finset ℂ} (hreg : RegularSupport s) (hv : v ⊆ s)
    (hull : (s : Set ℂ) ⊆ convexHull ℝ (v : Set ℂ)) : v = s := by
  classical
  refine Finset.Subset.antisymm hv ?_
  intro z hz
  by_contra hnz
  obtain ⟨w,B,_,hsh⟩ := hreg
  have hn : s.card ≠ 0 := (Finset.card_pos.mpr ⟨z,hz⟩).ne'
  let f : ℂ →ₗ[ℝ] ℝ := (z.re-w.re) • Complex.reLm + (z.im-w.im) • Complex.imLm
  have hlt (x : ℂ) (hx : x ∈ v) : f x < f z := by
    have hr := same_radius hn hsh (hv hx) hz
    have hs : Complex.normSq (x-w) = Complex.normSq (z-w) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hr]
    have hpos := Complex.normSq_pos.mpr (sub_ne_zero.mpr (show x ≠ z from fun e => hnz (e ▸ hx)))
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hs hpos
    change (z.re-w.re)*x.re + (z.im-w.im)*x.im < (z.re-w.re)*z.re + (z.im-w.im)*z.im
    nlinarith
  exact (lt_irrefl (f z)) ((convexHull_min (fun x hx => hlt x hx)
    (convex_halfSpace_lt f.isLinear (f z))) (hull hz))

end SchoenbergStarter.Isoperimetric
