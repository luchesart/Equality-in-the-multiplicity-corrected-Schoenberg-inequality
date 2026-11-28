import SchoenbergStarter.StepOne

/-! The quartic in Section 4, including its actual roots, moments and critical positions. -/
open Polynomial
noncomputable section
namespace SchoenbergStarter.Audit

def quartic : ℂ[X] := (X - C 3)^2 * ((X+1)^2+2)
def quarticPlus : ℂ := ⟨-1, Real.sqrt 2⟩
def quarticMinus : ℂ := ⟨-1, -Real.sqrt 2⟩

private theorem sqrt_two_sq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)

theorem quarticPlus_normSq : Complex.normSq quarticPlus = 3 := by
  norm_num [quarticPlus, Complex.normSq_mk, sqrt_two_sq]

theorem quarticMinus_normSq : Complex.normSq quarticMinus = 3 := by
  norm_num [quarticMinus, Complex.normSq_mk, sqrt_two_sq]

private theorem quartic_root_sum : quarticPlus + quarticMinus = -2 := by
  apply Complex.ext <;> norm_num [quarticPlus, quarticMinus]

private theorem quartic_root_product : quarticPlus * quarticMinus = 3 := by
  apply Complex.ext <;> norm_num [quarticPlus, quarticMinus, Complex.mul_re, Complex.mul_im, sqrt_two_sq]

private theorem quadratic_factor :
    (X - C quarticPlus) * (X - C quarticMinus) = ((X+1)^2+2 : ℂ[X]) := by
  have hs := congrArg (Polynomial.C (R := ℂ)) quartic_root_sum
  have hp := congrArg (Polynomial.C (R := ℂ)) quartic_root_product
  simp only [map_add, map_neg, map_mul, map_ofNat] at hs hp
  linear_combination -X * hs + hp

theorem quartic_expanded : quartic = X^4 - 4*X^3 + 27 := by
  unfold quartic
  rw [map_ofNat]
  ring

theorem quartic_roots : quartic.roots = (3 : ℂ) ::ₘ 3 ::ₘ quarticPlus ::ₘ quarticMinus ::ₘ 0 := by
  let s : Multiset ℂ := 3 ::ₘ 3 ::ₘ quarticPlus ::ₘ quarticMinus ::ₘ 0
  have hp : (s.map (fun a => X - C a)).prod = quartic := by
    simp only [s, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons,
      Multiset.prod_zero, mul_one, quartic, ← quadratic_factor]
    ring
  exact (congrArg Polynomial.roots hp).symm.trans (roots_multiset_prod_X_sub_C s)

theorem quartic_degree : quartic.natDegree = 4 := by
  rw [← card_roots_complex, quartic_roots]
  simp

theorem quartic_derivative : quartic.derivative = C 4 * (X^2 * (X - C 3)) := by
  rw [quartic_expanded]
  norm_num [derivative_sub, derivative_add, derivative_mul, derivative_X_pow, map_ofNat]
  ring

theorem quartic_derivative_roots : quartic.derivative.roots = (0 : ℂ) ::ₘ 0 ::ₘ 3 ::ₘ 0 := by
  rw [quartic_derivative, roots_C_mul _ (by norm_num : (4 : ℂ) ≠ 0),
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (X_sub_C_ne_zero _)),
    roots_X_pow, roots_X_sub_C]
  rfl

theorem quartic_genuine : genuineCriticalRoots quartic = (0 : ℂ) ::ₘ 0 ::ₘ 0 := by
  rw [genuineCriticalRoots, quartic_derivative_roots]
  have h₀ : quartic.eval 0 ≠ 0 := by norm_num [quartic]
  have h₃ : quartic.eval 3 = 0 := by norm_num [quartic]
  change Multiset.filter (fun w => quartic.eval w ≠ 0)
    ((0 : ℂ) ::ₘ 0 ::ₘ 3 ::ₘ 0) = _
  simp only [Multiset.filter_cons, h₀, h₃, ne_eq, not_true_eq_false, ↓reduceIte,
    Multiset.filter_zero]
  simp

theorem quartic_centroid : rootCentroid quartic = 1 := by
  rw [rootCentroid, quartic_roots, quartic_degree]
  norm_num [Multiset.sum_cons, quartic_root_sum]

theorem quartic_variance : rootVariance quartic = 5 := by
  rw [rootVariance, quartic_roots, quartic_degree, quartic_centroid]
  norm_num [Multiset.sum_cons, quarticPlus, quarticMinus, Complex.normSq_apply, sqrt_two_sq]

theorem quartic_deficit : polynomialDeficit quartic = 4 := by
  rw [polynomialDeficit, quartic_degree, quartic_variance, quartic_derivative_roots, quartic_centroid]
  norm_num [Multiset.sum_cons, Complex.normSq_apply]

end SchoenbergStarter.Audit
