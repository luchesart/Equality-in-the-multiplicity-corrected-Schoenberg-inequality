import SchoenbergStarter.ActualPolynomial
import Mathlib.Tactic

/-! The stable triangle of poles and the effect of doubling one polynomial root. -/
noncomputable section
open Polynomial

namespace SchoenbergStarter.ControlTriangle

/-- The three poles lie on the circle of radius one half. -/
def polePolynomial : ℂ[X] := X ^ 3 - C (1 / 8)

/-- The same pole support with the positive real polynomial root doubled. -/
def doubledPolynomial : ℂ[X] := (X - C (1 / 2)) * polePolynomial

/-- The monic numerator after reducing the second logarithmic derivative. -/
def splitNumerator : ℂ[X] := X ^ 2 + C (1 / 8) * X + C (1 / 16)

/-- The normalized logarithmic derivative of the original polynomial. -/
theorem cubic_transfer (z : ℂ) :
    polePolynomial.derivative.eval z / (3 * polePolynomial.eval z) =
      z ^ 2 / polePolynomial.eval z := by
  have hd : polePolynomial.derivative.eval z = 3 * z^2 := by
    simp [polePolynomial, derivative_sub]
    norm_num
  rw [hd]
  exact mul_div_mul_left _ _ (by norm_num)

private theorem cubic_eval (z : ℂ) : polePolynomial.eval z = z ^ 3 - 1 / 8 := by
  simp [polePolynomial]

theorem pole_radius {z : ℂ} (hz : polePolynomial.IsRoot z) : ‖z‖ = 1 / 2 := by
  have he : z ^ 3 = 1 / 8 := sub_eq_zero.mp ((cubic_eval z).symm.trans hz)
  apply (show Odd 3 from ⟨1, rfl⟩).pow_inj.mp
  simpa only [norm_pow, norm_div, norm_one, Complex.norm_ofNat, one_div, inv_pow, norm_inv,
    show (2:ℝ)^3 = 8 by norm_num] using congrArg (‖·‖) he

private theorem polePolynomial_ne : polePolynomial ≠ 0 := by
  intro h
  have hh := congrArg (eval (0 : ℂ)) h
  norm_num [polePolynomial] at hh

/-- All three roots are simple, including the positive real one. -/
theorem simple_poles {z : ℂ} (hz : polePolynomial.IsRoot z) :
    polePolynomial.rootMultiplicity z = 1 := by
  have hpos := (rootMultiplicity_pos polePolynomial_ne).mpr hz
  have hn : ¬ 1 < polePolynomial.rootMultiplicity z := by
    intro h
    have hd := ((one_lt_rootMultiplicity_iff_isRoot polePolynomial_ne).mp h).2
    have ez : z ≠ 0 := by
      intro he
      have h := pole_radius hz
      simp [he] at h
    norm_num [IsRoot, polePolynomial, derivative_sub, ez] at hd
  omega

theorem three_stable_poles : polePolynomial.roots.toFinset.card = 3 ∧
    ∀ z, polePolynomial.IsRoot z → ‖z‖ < 1 := by
  classical
  refine ⟨?_, fun z hz => by rw [pole_radius hz]; norm_num⟩
  have hnod : polePolynomial.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    rw [count_roots]
    by_cases hz : polePolynomial.IsRoot z
    · rw [simple_poles hz]
    · rw [rootMultiplicity_eq_zero hz]
      decide
  rw [Multiset.toFinset_card_of_nodup hnod, card_roots_complex]
  exact natDegree_X_pow_sub_C

/-- These are exactly the relative pole multiplicities in the second realization. -/
theorem doubled_residues {z : ℂ} (hz : polePolynomial.IsRoot z) :
    (doubledPolynomial.rootMultiplicity z : ℂ) / 4 = if z = 1/2 then 1/2 else 1/4 := by
  classical
  rw [doubledPolynomial, rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) polePolynomial_ne),
    rootMultiplicity_X_sub_C, simple_poles hz]
  split_ifs <;> norm_num

private theorem doubled_derivative_at (z : ℂ) :
    doubledPolynomial.derivative.eval z = 4 * (z - 1 / 2) * splitNumerator.eval z := by
  simp [doubledPolynomial, polePolynomial, splitNumerator, derivative_mul, derivative_sub]
  ring

/-- Changing the simple pole weights preserves the denominator in reduced form. -/
theorem doubled_transfer (z : ℂ) (hz : polePolynomial.eval z ≠ 0) :
    doubledPolynomial.derivative.eval z / (4 * doubledPolynomial.eval z) =
      splitNumerator.eval z / polePolynomial.eval z := by
  have hhalf : z - 1 / 2 ≠ 0 := by
    intro e
    have ez := sub_eq_zero.mp e
    apply hz
    rw [cubic_eval, ez]
    norm_num
  rw [doubled_derivative_at]
  simp only [doubledPolynomial, eval_mul, eval_sub, eval_X, eval_C]
  rw [← mul_assoc (4:ℂ)]
  exact mul_div_mul_left _ _ (mul_ne_zero (by norm_num) hhalf)

/-- A complex zero for the perturbed numerator and its conjugate. -/
def splitPlus : ℂ := ⟨-(1 / 16), Real.sqrt 15 / 16⟩
def splitMinus : ℂ := ⟨-(1 / 16), -(Real.sqrt 15 / 16)⟩

private theorem split_sum : splitPlus + splitMinus = -(1 / 8) := by
  apply Complex.ext <;> norm_num [splitPlus, splitMinus, Complex.div_re, Complex.div_im,
    Complex.normSq_apply]

private theorem split_product : splitPlus * splitMinus = 1 / 16 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)
  apply Complex.ext <;>
    norm_num [splitPlus, splitMinus, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> nlinarith

theorem split_distinct : splitPlus ≠ splitMinus := by
  intro h
  have hpos : 0 < Real.sqrt 15 := by positivity
  have hi := congrArg Complex.im h
  change Real.sqrt 15 / 16 = -(Real.sqrt 15 / 16) at hi
  linarith

theorem split_factorization :
    splitNumerator = (X - C splitPlus) * (X - C splitMinus) := by
  have hs := congrArg (Polynomial.C (R := ℂ)) split_sum
  have hp := congrArg (Polynomial.C (R := ℂ)) split_product
  simp only [map_add, map_neg, map_mul] at hs hp
  unfold splitNumerator
  linear_combination X * hs - hp

/-- The two distinct values are precisely the zeros, both with multiplicity one. -/
theorem split_roots :
    splitNumerator.roots = splitPlus ::ₘ splitMinus ::ₘ 0 ∧ splitPlus ≠ splitMinus := by
  refine ⟨?_, split_distinct⟩
  rw [split_factorization, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  rfl

private theorem split_norm (z : ℂ) (hr : z.re = -(1/16))
    (hi : z.im ^ 2 = 15 / 256) : ‖z‖ = 1/4 := by
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply, hr] at hs
  nlinarith [norm_nonneg z]

/-- The poles are on radius one half, the new zeros on radius one quarter, so no cancellation
is hidden by the displayed rational formula. -/
theorem split_zero_radius {z : ℂ} (hz : splitNumerator.IsRoot z) : ‖z‖ = 1/4 := by
  have hp := hz
  rw [IsRoot, split_factorization, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
    mul_eq_zero, sub_eq_zero, sub_eq_zero] at hp
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)
  rcases hp with rfl | rfl
  · apply split_norm _ rfl
    change (Real.sqrt 15 / 16)^2 = _
    nlinarith
  · apply split_norm _ rfl
    change (-(Real.sqrt 15 / 16))^2 = _
    nlinarith

theorem split_coprime_at_roots {z : ℂ} (hz : splitNumerator.IsRoot z) :
    polePolynomial.eval z ≠ 0 := by
  intro hp
  have h := (split_zero_radius hz).symm.trans (pole_radius hp)
  norm_num at h

/-- The simple-root transfer has only the double zero at the origin. The weighted
transfer has the two distinct values printed in the paper instead. -/
theorem triangle_transfer_zeros {z : ℂ} (hz : polePolynomial.eval z ≠ 0) :
    (polePolynomial.derivative.eval z / (3 * polePolynomial.eval z) = 0 ↔ z = 0) ∧
    (doubledPolynomial.derivative.eval z / (4 * doubledPolynomial.eval z) = 0 ↔
      z = splitPlus ∨ z = splitMinus) := by
  rw [cubic_transfer, doubled_transfer z hz]
  simp [div_eq_zero_iff, hz, split_factorization, sub_eq_zero]

/-- The original numerator is exactly X² and its double zero does not cancel. -/
theorem original_double_zero :
    ((X:ℂ[X])^2).rootMultiplicity 0 = 2 ∧ polePolynomial.eval 0 ≠ 0 := by
  constructor
  · simpa using rootMultiplicity_X_sub_C_pow (0:ℂ) 2
  · norm_num [polePolynomial]

theorem split_locations :
    splitPlus = (-1 + Complex.I * (Real.sqrt 15 : ℂ)) / 16 ∧
    splitMinus = (-1 - Complex.I * (Real.sqrt 15 : ℂ)) / 16 := by
  constructor <;> apply Complex.ext <;>
    norm_num [splitPlus, splitMinus, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply]
  ring

end SchoenbergStarter.ControlTriangle
