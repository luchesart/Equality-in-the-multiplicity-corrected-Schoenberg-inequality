import SchoenbergStarter.LineGeometry
import SchoenbergStarter.SimpleEquality
import SchoenbergStarter.MultiplePolygon
import SchoenbergStarter.RadialGrouped
import SchoenbergStarter.ActualPolynomial

/-! Necessity of the geometric alternatives for arbitrary positive normalized masses. -/
open scoped BigOperators
open Polynomial PolynomialGeometry

namespace SchoenbergStarter

noncomputable def groupedDeficit {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ) (c : ℂ) : ℝ :=
  (∑ i, (1-2*t i)*Complex.normSq (α i - c)) -
    (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
      (fun z => Complex.normSq (z-c))).sum)

/-- Zero residual at a repeated numerator root forces all the source radii to coincide. -/
theorem grouped_radii_equal {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (ht : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ)*(α i-c) = 0) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hr : 2 ≤ (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.count w)
    (heq : correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      groupedDeficit α t c) : ∀ i, ‖α i-w‖ = ‖α 0-w‖ := by
  let s := fun i => Complex.normSq (α i-w)
  have h := grouped_radial_gap α t ht hs c hc w hsep hr
  change _ + radialFactor t s ≤ groupedDeficit α t c at h
  rw [heq] at h
  have hbounds : radialMax s ≤ radialMin s := by
    by_contra! hlt
    have hpos := radialFactor_pos t s ht (fun i => Complex.normSq_pos.mpr (sub_ne_zero.mpr (hsep i).symm)) hlt
    linarith
  intro i
  have hz : s i = s 0 := le_antisymm
    ((le_radialMax s i).trans (hbounds.trans (radialMin_le s 0)))
    ((le_radialMax s 0).trans (hbounds.trans (radialMin_le s i)))
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [Complex.sq_norm] using hz

/-- A simple genuine position forces a line. Otherwise every position has
order at least two and hence equals the single weighted barycentre. -/
theorem grouped_equality_necessity {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (t : Fin (d+1) → ℝ) (ht : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ)*(α i-c) = 0)
    (heq : correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      groupedDeficit α t c) :
    SourceLine α ∨ ∃ w B : ℂ, 3 ≤ d+1 ∧ B ≠ 0 ∧ (∀ i, t i = 1/(d+1 : ℝ)) ∧
      ∀ i, (α i-w)^(d+1) = B := by
  classical
  by_cases hsmall : d < 2
  · exact Or.inl (sourceLine_of_small α hα hsmall)
  have hd : 2 ≤ d := by omega
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  have hmass : Source.mass Finset.univ (fun i => (t i : ℂ)) ≠ 0 := by
    simp [Source.mass, ← Complex.ofReal_sum, hs]
  have hseparate (w : ℂ) (hw : w ∈ q.roots) (i) : w ≠ α i := by
    rintro rfl
    exact (Source.numerator_ne_zero_at_source _ _ _ hα.injOn hmass (Finset.mem_univ i)
      (by exact_mod_cast (ht i).ne')) (isRoot_of_mem_roots hw)
  by_cases hsimple : ∃ w, q.roots.count w = 1
  · obtain ⟨w, hw⟩ := hsimple
    have hsep := hseparate w (Multiset.count_pos.mp (by omega))
    obtain ⟨η, hphase⟩ := simple_equality_line α t ht hs c hc w hsep hw heq
    exact Or.inl (sourceLine_of_common_phase α w η hsep hphase)
  have hcard : q.roots.card = d := by
    rw [card_roots_complex]
    simpa [q] using (Source.numerator_isMonicOfDegree Finset.univ α (fun i => (t i : ℂ)) hmass).natDegree_eq
  have hex : q.roots ≠ 0 := fun h => by simp [h] at hcard; omega
  obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hex
  have hrad (v : ℂ) (hv : v ∈ q.roots) : ∀ i, ‖α i-v‖ = ‖α 0-v‖ := by
    have hpos := (Multiset.count_pos.mpr hv)
    have hnot : q.roots.count v ≠ 1 := fun h => hsimple ⟨v,h⟩
    exact grouped_radii_equal α t ht hs c hc v (hseparate v hv) (by change 2 ≤ q.roots.count v; omega) heq
  have hcentre (v : ℂ) (hv : v ∈ q.roots) : v = ∑ i,(t i : ℂ)*α i :=
    equidistant_root_is_barycenter α t hs v (hseparate v hv) hv (hrad v hv)
  have hall : q.roots = Multiset.replicate d w := Multiset.eq_replicate.mpr
    ⟨hcard, fun v hv => (hcentre v hv).trans (hcentre w hw).symm⟩
  obtain ⟨hm, hp⟩ := single_position_regular α t ht hs w (hseparate w hw) hall (hrad w hw)
  exact Or.inr ⟨w, (α 0-w)^(d+1), by omega, pow_ne_zero _ (sub_ne_zero.mpr (hseparate w hw 0).symm), hm, hp⟩

end SchoenbergStarter
