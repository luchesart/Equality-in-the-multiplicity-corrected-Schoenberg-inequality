import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! Real coordinates for the 2n+1 distinct boundary points in the sharpness construction. -/
noncomputable section
open Polynomial Filter
open scoped Topology

namespace SchoenbergStarter.Crossing

/-- Rational parametrization of the unit circle near 1. -/
def circleParam (x : ℝ) : ℂ :=
  ⟨(1-x^2)/(1+x^2), 2*x/(1+x^2)⟩

@[simp] theorem circleParam_zero : circleParam 0 = 1 := by
  apply Complex.ext <;> norm_num [circleParam]

theorem circleParam_norm (x : ℝ) : ‖circleParam x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [circleParam, one_pow]
  field_simp
  nlinarith [sq_nonneg x]

theorem circleParam_injective : Function.Injective circleParam := by
  have hrec (x : ℝ) : (circleParam x).im / (1+(circleParam x).re) = x := by
    change (2*x/(1+x^2)) / (1 + (1-x^2)/(1+x^2)) = x
    have hp : 1+x^2 ≠ 0 := by positivity
    field_simp [hp]
    ring
  intro x y h
  rw [← hrec x, ← hrec y, h]

theorem continuous_circleParam : Continuous circleParam := by
  have hC : ∀ x : ℝ, 1+x^2 ≠ 0 := fun x => by positivity
  change Continuous (fun x : ℝ => Complex.mk ((1-x^2)/(1+x^2)) (2*x/(1+x^2)))
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop (disch := assumption)

def offset (n : ℕ) (i : Fin (2*n+1)) : ℝ := (i.val : ℝ) - (n : ℝ)

def sharpNode (n : ℕ) (t : ℝ) (i : Fin (2*n+1)) : ℂ :=
  circleParam (t * offset n i)

def sharpCoordinate {n : ℕ} (j : Fin n) (t : ℝ) : ℝ :=
  (circleParam (t * ((j.val : ℝ)+1))).re

def sharpParameters (n : ℕ) (t : ℝ) : List ℝ :=
  List.ofFn (fun j : Fin n => sharpCoordinate j t)

@[simp] theorem sharpNode_zero (n : ℕ) (i : Fin (2*n+1)) : sharpNode n 0 i = 1 := by
  simp [sharpNode]

@[simp] theorem sharpParameters_zero (n : ℕ) : sharpParameters n 0 = List.replicate n 1 := by
  simp [sharpParameters, sharpCoordinate, List.ofFn_const]

theorem continuous_sharpNode (n : ℕ) (i : Fin (2*n+1)) :
    Continuous (fun t => sharpNode n t i) :=
  continuous_circleParam.comp (continuous_id.mul continuous_const)

theorem continuous_sharpCoordinate {n : ℕ} (j : Fin n) :
    Continuous (sharpCoordinate j) :=
  Complex.continuous_re.comp (continuous_circleParam.comp (continuous_id.mul continuous_const))

theorem sharpNode_injective (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    Function.Injective (sharpNode n t) := by
  intro i j h
  have he := mul_left_cancel₀ ht (circleParam_injective h)
  have hv : (i.val : ℝ) = (j.val : ℝ) := sub_left_inj.mp he
  exact Fin.ext (Nat.cast_inj.mp hv)

private theorem offset_cases (n : ℕ) (i : Fin (2*n+1)) :
    offset n i = 0 ∨ ∃ j : Fin n, offset n i = (j.val : ℝ)+1 ∨ offset n i = -((j.val : ℝ)+1) := by
  rcases lt_trichotomy i.val n with hi|hi|hi
  · let j : Fin n := ⟨n-i.val-1, by omega⟩
    have hj : j.val + 1 + i.val = n := by dsimp [j]; omega
    have hr : (j.val : ℝ)+1+(i.val : ℝ) = (n : ℝ) := by exact_mod_cast hj
    exact Or.inr ⟨j, Or.inr (by dsimp [offset]; linarith)⟩
  · exact Or.inl (by simp [offset, hi])
  · let j : Fin n := ⟨i.val-n-1, by omega⟩
    have hj : j.val + 1 + n = i.val := by dsimp [j]; omega
    have hr : (j.val : ℝ)+1+(n : ℝ) = (i.val : ℝ) := by exact_mod_cast hj
    exact Or.inr ⟨j, Or.inl (by dsimp [offset]; linarith)⟩

theorem sharpNode_vanishing_factor (n : ℕ) (t : ℝ) (i : Fin (2*n+1)) :
    (sharpNode n t i).im = 0 ∨ (sharpNode n t i).re ∈ sharpParameters n t := by
  rcases offset_cases n i with h | ⟨j,h|h⟩
  · left
    simp [sharpNode, h]
  · exact Or.inr (List.mem_ofFn.mpr ⟨j, by simp [sharpNode, sharpCoordinate, h]⟩)
  · right
    apply List.mem_ofFn.mpr
    refine ⟨j, ?_⟩
    simp only [sharpNode, sharpCoordinate, h, circleParam, mul_neg, neg_sq]

end SchoenbergStarter.Crossing
