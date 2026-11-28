import SchoenbergStarter.StepOne
import SchoenbergStarter.RadialGrouped

/-! The radial remainder estimate for an actual multiple critical point of a polynomial. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry

namespace SchoenbergStarter

private theorem root_support_nonempty (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Nonempty ↥p.roots.toFinset := by
  have hr : p.roots ≠ 0 := fun h => by simp [← card_roots_complex p, h] at hn
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hr
  exact ⟨⟨z, Multiset.mem_toFinset.mpr hz⟩⟩

/-- Least root multiplicity divided by the degree, over the distinct roots of p. -/
def minimumRelativeMultiplicity (p : ℂ[X]) (hn : 0 < p.natDegree) : ℝ := by
  letI := root_support_nonempty p hn
  exact radialMin (fun z : ↥p.roots.toFinset => (p.roots.count (z : ℂ) : ℝ) / p.natDegree)

/-- Distance from w to a nearest root of p. -/
def nearestRootDistance (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) : ℝ := by
  letI := root_support_nonempty p hn
  exact radialMin (fun z : ↥p.roots.toFinset => ‖(z : ℂ) - w‖)

/-- Distance from w to a farthest root of p. -/
def farthestRootDistance (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) : ℝ := by
  letI := root_support_nonempty p hn
  exact radialMax (fun z : ↥p.roots.toFinset => ‖(z : ℂ) - w‖)

/-- Once the multiplicity correction is subtracted from the classical deficit,
each multiple genuine critical position contributes a radial lower bound. -/
theorem polynomial_radial_gap (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (w : ℂ)
    (hw : p.eval w ≠ 0) (hr : 2 ≤ p.derivative.rootMultiplicity w) :
    let hd : 0 < p.natDegree := by omega
    let dmin := nearestRootDistance p hd w
    let dmax := farthestRootDistance p hd w
    minimumRelativeMultiplicity p hd * (dmin / dmax) ^ 4 * (dmax ^ 2 - dmin ^ 2) ≤
      polynomialDeficit p - polynomialCorrection p := by
  classical
  dsimp only
  have hd : 0 < p.natDegree := by omega
  letI := root_support_nonempty p hd
  obtain ⟨d, e, hm, htotal, hp⟩ := exists_root_enumeration p hd
  let α (i : Fin (d+1)) : ℂ := e i
  let m (i : Fin (d+1)) := p.roots.count (α i)
  let q := Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))
  let c := rootCentroid p
  change ∀ i, 0 < m i at hm
  change ∑ i, m i = p.natDegree at htotal
  change p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ α m at hp
  have hα : Function.Injective α := Subtype.val_injective.comp e.injective
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hn
  have ha := leadingCoeff_ne_zero.mpr hp0
  have hc : c = ∑ i, (rootWeight m i : ℂ) * α i :=
    (congrArg rootCentroid hp).trans (source_centroid α m _ ha)
  have hs := sum_rootWeight m hm
  have hc0 : ∑ i, (rootWeight m i : ℂ) * (α i - c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← hc, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul, sub_self]
  have hg := genuine_derivative_roots_eq α hα m hm p.leadingCoeff ha
  have hΔ := polynomial_deficit_eq α m hm p.leadingCoeff ha c
  have hv := source_variance α m p.leadingCoeff ha
  dsimp only at hg hΔ hv
  rw [← hp] at hg hΔ hv
  have hsep (i : Fin (d+1)) : w ≠ α i := by
    intro hwi
    exact hw <| hwi ▸ isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e i).property)
  have horder : 2 ≤ q.roots.count w := by
    change 2 ≤ (Source.numerator _ _ _).roots.count w
    rw [← hg, Multiset.count_filter_of_pos (p := fun z => p.eval z ≠ 0) (a := w) hw, Polynomial.count_roots]
    exact hr
  have hbound := grouped_radial_gap α (rootWeight m) (rootWeight_pos m hm) hs c hc0 w hsep horder
  have hcorr : polynomialCorrection p = correction α q.roots := by
    calc
      _ = correction α (genuineCriticalRoots p) :=
        (correction_equiv e (fun z : ↥p.roots.toFinset => (z : ℂ)) (genuineCriticalRoots p)).symm
      _ = _ := congrArg (correction α) hg
  have hmass (i : Fin (d+1)) : rootWeight m i = (p.roots.count (e i : ℂ) : ℝ) / p.natDegree := by
    rw [rootWeight, htotal]
  have hfactor :
      radialFactor (rootWeight m) (fun i => Complex.normSq (α i-w)) =
      minimumRelativeMultiplicity p hd *
        (nearestRootDistance p hd w / farthestRootDistance p hd w)^4 *
        (farthestRootDistance p hd w ^ 2 - nearestRootDistance p hd w ^ 2) := by
    rw [show rootWeight m = (fun i => (p.roots.count (e i : ℂ) : ℝ) / p.natDegree) from funext hmass]
    have heq := radialFactor_equiv e
      (fun z : ↥p.roots.toFinset => (p.roots.count (z : ℂ) : ℝ) / p.natDegree)
      (fun z : ↥p.roots.toFinset => Complex.normSq ((z : ℂ)-w))
    exact heq.trans (radialFactor_normSq _ (fun z : ↥p.roots.toFinset => (z : ℂ)) w)
  rw [← hfactor, hcorr]
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  refine hbound.trans_eq ?_
  unfold polynomialDeficit
  rw [hv]
  exact hΔ.symm


/-- If the nearest and farthest roots have different radii, the corrected
inequality is strict at every genuine critical point of order at least two. -/
theorem polynomial_strict_of_radial_spread (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (w : ℂ)
    (hw : p.eval w ≠ 0) (hr : 2 ≤ p.derivative.rootMultiplicity w)
    (hspread : nearestRootDistance p (by omega) w < farthestRootDistance p (by omega) w) :
    polynomialCorrection p < polynomialDeficit p := by
  classical
  have hd : 0 < p.natDegree := by omega
  letI := root_support_nonempty p hd
  have hm : 0 < minimumRelativeMultiplicity p hd := by
    apply radialMin_pos
    intro z
    exact div_pos (by exact_mod_cast (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp z.property)))
      (by exact_mod_cast hd)
  have hmin : 0 < nearestRootDistance p hd w := by
    apply radialMin_pos
    intro z
    apply norm_pos_iff.mpr ∘ sub_ne_zero.mpr
    intro hzw
    exact hw (hzw ▸ isRoot_of_mem_roots (Multiset.mem_toFinset.mp z.property))
  have hmax := hmin.trans hspread
  have hpow : nearestRootDistance p hd w ^ 2 < farthestRootDistance p hd w ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hspread) (add_pos hmin hmax)]
  have hpositive := mul_pos (mul_pos hm (pow_pos (div_pos hmin hmax) 4)) (sub_pos.mpr hpow)
  exact sub_pos.mp (hpositive.trans_le (polynomial_radial_gap p hn w hw hr))

/-- At corrected equality, every polynomial root has the same distance from
each multiple genuine critical point. -/
theorem polynomial_roots_equidistant_of_equality (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (w : ℂ) (hw : p.eval w ≠ 0) (hr : 2 ≤ p.derivative.rootMultiplicity w)
    (heq : polynomialDeficit p = polynomialCorrection p) {z : ℂ} (hz : z ∈ p.roots) :
    ‖z - w‖ = nearestRootDistance p (by omega) w := by
  classical
  have hd : 0 < p.natDegree := by omega
  letI := root_support_nonempty p hd
  have hlow := radialMin_le (fun x : ↥p.roots.toFinset => ‖(x : ℂ) - w‖)
    ⟨z, Multiset.mem_toFinset.mpr hz⟩
  have hhigh := le_radialMax (fun x : ↥p.roots.toFinset => ‖(x : ℂ) - w‖)
    ⟨z, Multiset.mem_toFinset.mpr hz⟩
  have hsame : farthestRootDistance p hd w ≤ nearestRootDistance p hd w := by
    apply le_of_not_gt
    intro hspread
    exact (polynomial_strict_of_radial_spread p hn w hw hr hspread).ne heq.symm
  exact le_antisymm (hhigh.trans hsame) hlow

end SchoenbergStarter
