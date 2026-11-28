import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! For any positive side lengths choose a common scale so that their arctangents
sum to π. Strict Jensen provides the sharp perimeter bound and equilateral equality case. -/
noncomputable section
open Finset Real Set
open scoped BigOperators
namespace SchoenbergStarter.PolygonAngles

private theorem polygonAngle_mem {K : ℕ} (hk : 3 ≤ K) :
    0 < Real.pi / K ∧ Real.pi / K < Real.pi / 2 := by
  have hK : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K : ℝ) := by linarith
  exact ⟨by positivity, (div_lt_iff₀ hp).mpr (by nlinarith [Real.pi_pos])⟩

/-- A common positive scale puts the sum of the arctangents at precisely π. -/
theorem exists_angle_scale {K : ℕ} (hK : 3 ≤ K) (l : Fin K → ℝ) (hl : ∀ i, 0 < l i) :
    ∃ s : ℝ, 0 < s ∧ (∑ i, Real.arctan (s * l i)) = Real.pi := by
  let θ := Real.pi / K
  have hθ : 0 < θ ∧ θ < Real.pi / 2 := polygonAngle_mem hK
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have htan : Real.arctan (Real.tan θ) = θ :=
    Real.arctan_tan (by linarith [Real.pi_pos, hθ.1]) hθ.2
  let u := ∑ i, Real.tan θ / l i
  have hu : 0 ≤ u := Finset.sum_nonneg fun i _ => (div_pos ht (hl i)).le
  have hi (i : Fin K) : Real.tan θ / l i ≤ u :=
    Finset.single_le_sum (fun j _ => (div_pos ht (hl j)).le) (Finset.mem_univ i)
  have hb (i : Fin K) : θ ≤ Real.arctan (u * l i) := by
    rw [←htan]
    exact Real.arctan_le_arctan ((div_le_iff₀ (hl i)).mp (hi i))
  let f := fun s : ℝ => ∑ i, Real.arctan (s * l i)
  have hKp : (K:ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hsum : (∑ _i : Fin K, θ) = Real.pi := by
    simp [θ]
    field_simp
  have hfu : Real.pi ≤ f u := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ => hb i
  have hf0 : f 0 = 0 := by simp [f]
  have hfc : Continuous f := by
    apply continuous_finset_sum
    intro i _
    exact Real.continuous_arctan.comp (continuous_id.mul continuous_const)
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hu hfc.continuousOn
    (show Real.pi ∈ Set.Icc (f 0) (f u) from ⟨by rw [hf0]; exact Real.pi_pos.le, hfu⟩)
  refine ⟨s, ?_, hs'⟩
  apply lt_of_le_of_ne hs.1
  rintro rfl
  linarith [Real.pi_pos]

private theorem strictConcave_arctan : StrictConcaveOn ℝ (Set.Ioi 0) Real.arctan := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi _) Real.continuous_arctan.continuousOn
  rw [isOpen_Ioi.interior_eq,Real.deriv_arctan]
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]

/-- The scale found above bounds the perimeter, with equality only for equal sides. -/
theorem angle_scale_perimeter {K : ℕ} (hK : 3 ≤ K) (l : Fin K → ℝ) (hl : ∀ i, 0 < l i)
    (s : ℝ) (hs : 0 < s) (hπ : ∑ i, Real.arctan (s * l i) = Real.pi) :
    K * Real.tan (Real.pi / K) ≤ s * ∑ i, l i ∧
      (K * Real.tan (Real.pi / K) = s * ∑ i, l i → ∀ i j, l i = l j) := by
  have hp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  let w : Fin K → ℝ := fun _ => (K:ℝ)⁻¹
  let p : Fin K → ℝ := fun i => s * l i
  have hw (i : Fin K) (_hi : i ∈ (univ : Finset (Fin K))) : 0 < w i := inv_pos.mpr hp
  have hw' : ∑ i, w i = 1 := by simp [w,hp.ne']
  have hm (i : Fin K) (_hi : i ∈ (univ : Finset (Fin K))) : p i ∈ Set.Ioi 0 := mul_pos hs (hl i)
  have g₁ : (∑ i, w i • Real.arctan (p i)) = Real.pi / K := by
    simp only [w,p,smul_eq_mul,←Finset.mul_sum,hπ]
    ring
  have g₂ : (∑ i, w i • p i) = (s * ∑ i, l i) / K := by
    simp only [w,p,smul_eq_mul,←Finset.mul_sum]
    ring
  have hj := strictConcave_arctan.concaveOn.le_map_sum (fun i hi => (hw i hi).le) hw' hm
  rw [g₁,g₂] at hj
  have harg := polygonAngle_mem hK
  have hat : Real.arctan (Real.tan (Real.pi/K)) = Real.pi/K :=
    Real.arctan_tan (by linarith [Real.pi_pos,harg.1]) harg.2
  have htan : Real.tan (Real.pi/K) ≤ (s * ∑ i, l i) / K :=
    Real.arctan_le_arctan_iff.mp (hat.le.trans hj)
  constructor
  · simpa [mul_comm] using (le_div_iff₀ hp).mp htan
  · intro heq i j
    have hm' : (s * ∑ i, l i) / K = Real.tan (Real.pi/K) := by rw [←heq]; field_simp
    have heq' : Real.arctan (∑ i, w i • p i) = ∑ i, w i • Real.arctan (p i) := by
      rw [g₂,g₁,hm',hat]
    have hij := strictConcave_arctan.eq_of_map_sum_eq hw hw' hm heq'.le
      (Finset.mem_univ i) (Finset.mem_univ j)
    exact mul_left_cancel₀ hs.ne' hij

end SchoenbergStarter.PolygonAngles
