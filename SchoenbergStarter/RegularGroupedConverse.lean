import SchoenbergStarter.PolygonConverse

/-! The grouped equality for any finite equally weighted regular polygon is
the polynomial equality for its simple-root polynomial, expressed in the
grouped coordinates. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry
namespace SchoenbergStarter

/-- Give every location one simple root.  The correction and the deficit
then agree separately with the two quantities of the grouped model. -/
theorem simple_source_transfers {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (t : Fin (d+1) → ℝ) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ) * (α i - c) = 0)
    (ht : ∀ i, t i = 1 / (d+1 : ℝ)) :
    let p := ∏ i, (X - C (α i))
    let roots := (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots
    polynomialCorrection p = correction α roots ∧
      polynomialDeficit p = (∑ i, (1 - 2*t i)*Complex.normSq (α i-c)) -
        (roots.map (fun w => Complex.normSq (w-c))).sum := by
  classical
  intro p roots
  let m : Fin (d+1) → ℕ := fun _ => 1
  have hm (i) : 0 < m i := Nat.zero_lt_one
  have hp : C 1 * Source.sourcePolynomial Finset.univ α m = p := by
    simp [Source.sourcePolynomial, m, p]
  have hweights : rootWeight m = t := by
    funext i
    rw [ht]
    simp [rootWeight, m]
  have hcentroid : rootCentroid p = c := by
    have ha := source_centroid α m 1 one_ne_zero
    rw [hp, hweights] at ha
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul] at hc
    exact ha.trans (sub_eq_zero.mp hc)
  have hpoly0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
  have hmem (z : ℂ) : z ∈ p.roots.toFinset ↔ ∃ i, α i = z := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def]
    simp [p, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    exact exists_congr (fun _ => eq_comm)
  let f (i : Fin (d+1)) : ↥p.roots.toFinset := ⟨α i, (hmem _).mpr ⟨i,rfl⟩⟩
  let e : Fin (d+1) ≃ ↥p.roots.toFinset := Equiv.ofBijective f
    ⟨fun _ _ h => hα (congrArg Subtype.val h), fun z => by
      obtain ⟨i, hi⟩ := (hmem _).mp z.property
      exact ⟨i, Subtype.ext hi⟩⟩
  have hg := genuine_derivative_roots_eq α hα m hm 1 one_ne_zero
  dsimp only at hg
  rw [hp, hweights] at hg
  have hcorr : polynomialCorrection p = correction α roots := by
    unfold polynomialCorrection
    rw [← correction_equiv e (fun z : ↥p.roots.toFinset => (z : ℂ))]
    exact congrArg (correction α) hg
  refine ⟨hcorr, ?_⟩
  have hD := polynomial_deficit_eq α m hm 1 one_ne_zero c
  have hV := source_variance α m 1 one_ne_zero
  dsimp only at hD hV
  rw [hp, hweights] at hD hV
  unfold polynomialDeficit
  rw [hcentroid] at hV ⊢
  rw [hV]
  exact hD


/-- Equal masses on a regular K-gon attain the complete corrected inequality
for positive real sources. Sending each vertex to a simple polynomial root
preserves the weighted deficit and its multiplicity correction. -/
theorem regular_grouped_equality {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (t : Fin (d+1) → ℝ) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) (hK : 3 ≤ d+1) (w B : ℂ)
    (hB : B ≠ 0) (hp : ∀ i, (α i - w)^(d+1) = B) (ht : ∀ i, t i = 1 / (d+1 : ℝ)) :
    let roots := (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots
    correction α roots = (∑ i, (1 - 2*t i)*Complex.normSq (α i-c)) -
        (roots.map (fun w => Complex.normSq (w-c))).sum := by
  obtain ⟨hE,hD⟩ := simple_source_transfers α hα t hs c hc ht
  rw [polygon_product_of_common_power α hα w B (by omega) hp] at hE hD
  have hpoly := polygon_polynomial_equality (d+1) 1 hK Nat.zero_lt_one w B 1 hB one_ne_zero
  simp only [map_one, pow_one, one_mul] at hpoly
  exact hE.symm.trans (hpoly.symm.trans hD)

end SchoenbergStarter
