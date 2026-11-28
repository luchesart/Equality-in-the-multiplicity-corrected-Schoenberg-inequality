import SchoenbergStarter.BoundaryCrossingNodes
import SchoenbergStarter.BoundaryCrossingBase

/-! The polynomial construction attains the positive boundary count in every degree. -/
noncomputable section
open Polynomial Filter
open scoped Topology

namespace SchoenbergStarter.Crossing

private theorem family_real_at_nodes (n : ℕ) (t : ℝ) (i : Fin (2*n+1)) :
    ((family (sharpParameters n t)).eval₂ Complex.ofRealHom (sharpNode n t i)).im = 0 := by
  let z := sharpNode n t i
  change ((family _).eval₂ _ z).im = 0
  have hz : ‖z‖ = 1 := circleParam_norm (t * offset n i)
  rw [family_im _ z hz]
  rcases sharpNode_vanishing_factor n t i with h | h
  · exact mul_eq_zero_of_left h _
  · apply mul_eq_zero_of_right
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨z.re, h, by simp⟩

/-- A real-coefficient polynomial with zero constant term sends 2B−3 distinct
unit points to the open positive ray. The parameter is chosen after intersecting
the finitely many neighborhoods on which each real part stays positive. -/
theorem sharp_disk_polynomial (B : ℕ) (hB : 2 ≤ B) :
    ∃ (G : ℝ[X]) (s : Finset ℂ), G ≠ 0 ∧ G.natDegree = B-1 ∧ G.eval 0 = 0 ∧
      s.card = 2*B-3 ∧ ∀ z ∈ s, ‖z‖=1 ∧ ((G.map Complex.ofRealHom).eval z).im=0 ∧
        0<((G.map Complex.ofRealHom).eval z).re := by
  classical
  let n := B-2
  let V (t : ℝ) (i : Fin (2*n+1)) :=
    (family (sharpParameters n t)).eval₂ Complex.ofRealHom (sharpNode n t i)
  have hc (i : Fin (2*n+1)) : Continuous (fun t => (V t i).re) :=
    Complex.continuous_re.comp (family_eval_continuous n (fun j => sharpCoordinate j)
      continuous_sharpCoordinate (fun t => sharpNode n t i) (continuous_sharpNode n i))
  have hinit (i : Fin (2*n+1)) : 0 < (V 0 i).re := by
    dsimp only [V]
    rw [sharpNode_zero, sharpParameters_zero]
    have hx := eval₂_hom (p := family (List.replicate n 1)) Complex.ofRealHom (1:ℝ)
    rw [map_one] at hx
    rw [hx]
    exact family_one_pos n
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < (V t i).re :=
    eventually_all.mpr (fun i => continuousAt_const.eventually_lt (hc i).continuousAt (hinit i))
  have hside : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < (V t i).re := hall.filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hpos⟩ := (hpositive.and hside).exists
  have ht' : 0 < t := ht
  let L := sharpParameters n t
  let s := Finset.univ.image (sharpNode n t)
  refine ⟨family L, s, family_ne_zero L, ?_, ?_, ?_, ?_⟩
  · rw [family_natDegree]
    simp only [L, sharpParameters, List.length_ofFn]
    dsimp [n]
    omega
  · simp [family]
  · rw [Finset.card_image_of_injective _ (sharpNode_injective n ht'.ne')]
    simp only [Finset.card_univ, Fintype.card_fin]
    dsimp [n]
    omega
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [eval_map]
    exact ⟨circleParam_norm _, family_real_at_nodes n t i, hpos i⟩

end SchoenbergStarter.Crossing
