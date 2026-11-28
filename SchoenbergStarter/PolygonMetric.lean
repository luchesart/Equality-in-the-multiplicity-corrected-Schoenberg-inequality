import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-! Perimeter and signed shoelace area of the affine regular root polygon. -/

noncomputable section
open scoped BigOperators
namespace SchoenbergStarter.PolygonMetric

/-- The oriented double area of a triangle with first vertex at zero. -/
def cross (z u : ℂ) : ℝ := z.re * u.im - z.im * u.re

/-- Sum of Euclidean edge lengths along an ordered chain. The last edge ends at v K. -/
def orderedPerimeter (K : ℕ) (v : ℕ → ℂ) : ℝ :=
  ∑ j ∈ Finset.range K, ‖v (j+1) - v j‖

/-- The usual signed shoelace area for a closed chain (v K = v 0). -/
def signedArea (K : ℕ) (v : ℕ → ℂ) : ℝ :=
  (∑ j ∈ Finset.range K, cross (v j) (v (j+1))) / 2

/-- The primitive counterclockwise rotation by one vertex. -/
def step (K : ℕ) : ℂ := Complex.exp ((2 * (Real.pi / K) : ℝ) * Complex.I)

def regularVertex (K : ℕ) (w a : ℂ) (j : ℕ) : ℂ := w + a * step K ^ j

theorem step_primitive {K : ℕ} (hK : K ≠ 0) : IsPrimitiveRoot (step K) K := by
  convert Complex.isPrimitiveRoot_exp K hK using 1
  unfold step
  congr 1
  push_cast
  ring

private theorem step_norm (K : ℕ) : ‖step K‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem regularVertex_closes {K : ℕ} (hK : K ≠ 0) (w a : ℂ) :
    regularVertex K w a K = regularVertex K w a 0 := by
  simp [regularVertex,(step_primitive hK).pow_eq_one]

private theorem cross_translate (w z u : ℂ) :
    cross (w + z) (w + u) = cross z u + (cross w u - cross w z) := by
  simp only [cross,Complex.add_re,Complex.add_im]
  ring

theorem signedArea_translate (K : ℕ) (w : ℂ) (v : ℕ → ℂ) (hv : v K = v 0) :
    signedArea K (fun j => w + v j) = signedArea K v := by
  simp only [signedArea,cross_translate,Finset.sum_add_distrib]
  rw [Finset.sum_range_sub (fun j => cross w (v j)), hv, sub_self, add_zero]

private theorem cross_rotate (z u : ℂ) : cross z (z * u) = ‖z‖ ^ 2 * u.im := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [cross, Complex.mul_re, Complex.mul_im]
  ring

theorem regularPolygon_signedArea {K : ℕ} (hK : K ≠ 0) (w a : ℂ) :
    signedArea K (regularVertex K w a) =
      K * ‖a‖ ^ 2 * Real.sin (2 * (Real.pi / K)) / 2 := by
  unfold regularVertex
  rw [signedArea_translate _ _ _ (by simp [(step_primitive hK).pow_eq_one])]
  have side (j : ℕ) :
      cross (a * step K ^ j) (a * step K ^ (j+1)) =
        ‖a‖ ^ 2 * Real.sin (2 * (Real.pi / K)) := by
    rw [pow_succ, ← mul_assoc, cross_rotate, norm_mul, norm_pow, step_norm]
    simp only [one_pow,mul_one]
    rw [show (step K).im = Real.sin (2 * (Real.pi / K)) from Complex.exp_ofReal_mul_I_im _]
  simp [signedArea,side]
  ring

private theorem chord_square (K : ℕ) :
    ‖step K - 1‖ ^ 2 = (2 * Real.sin (Real.pi/K)) ^ 2 := by
  have sq := Real.sin_sq_add_cos_sq (2 * (Real.pi/K))
  have half := Real.sin_sq_add_cos_sq (Real.pi/K)
  have re : (step K).re = Real.cos (2 * (Real.pi/K)) := Complex.exp_ofReal_mul_I_re _
  have im : (step K).im = Real.sin (2 * (Real.pi/K)) := Complex.exp_ofReal_mul_I_im _
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im, Complex.one_re,Complex.one_im,sub_zero,re,im]
  nlinarith [Real.cos_two_mul (Real.pi/K)]

theorem regularPolygon_perimeter {K : ℕ} (hK : 3 ≤ K) (w a : ℂ) :
    orderedPerimeter K (regularVertex K w a) =
      K * ‖a‖ * (2 * Real.sin (Real.pi / K)) := by
  have hk : (3:ℝ) ≤ K := by exact_mod_cast hK
  have hpos : 0 < (K:ℝ) := by linarith
  have hsin : 0 ≤ Real.sin (Real.pi / K) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) ((div_le_iff₀ hpos).mpr (by nlinarith [Real.pi_pos]))
  have hc : ‖step K - 1‖ = 2 * Real.sin (Real.pi / K) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (chord_square K)
  have side (j : ℕ) :
      ‖regularVertex K w a (j + 1) - regularVertex K w a j‖ =
        ‖a‖ * (2 * Real.sin (Real.pi/K)) := by
    rw [show regularVertex K w a (j + 1) - regularVertex K w a j =
        a * step K ^ j * (step K - 1) by simp only [regularVertex,pow_succ]; ring,
      norm_mul,norm_mul,norm_pow,step_norm,hc]
    simp
  simp [orderedPerimeter,side]
  ring

/-- The exact metric equality on a regular K-gon, with arbitrary centre and rotation. -/
theorem regularPolygon_metric_equality {K : ℕ} (hK : 3 ≤ K) (w a : ℂ) :
    orderedPerimeter K (regularVertex K w a) ^ 2 =
      4 * K * Real.tan (Real.pi / K) * signedArea K (regularVertex K w a) := by
  have hk : (3:ℝ) ≤ K := by exact_mod_cast hK
  have hp : 0 < (K:ℝ) := by linarith
  have hcos : 0 < Real.cos (Real.pi / K) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [show 0 < Real.pi / K by positivity, Real.pi_pos],
     (div_lt_iff₀ hp).mpr (by nlinarith [Real.pi_pos])⟩
  rw [regularPolygon_perimeter hK,regularPolygon_signedArea (by omega),Real.tan_eq_sin_div_cos,
    Real.sin_two_mul]
  field_simp [hcos.ne']
  ring

end SchoenbergStarter.PolygonMetric
