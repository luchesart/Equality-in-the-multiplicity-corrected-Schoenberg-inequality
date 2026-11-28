import SchoenbergStarter.BoundaryCrossingFamily

/-! Positivity at the limiting boundary point in the extremal construction. -/
open Polynomial
noncomputable section
namespace SchoenbergStarter.Crossing

/-- At the limiting parameters, the coefficients alternate in sign and the
constant coefficient is strictly positive. -/
private theorem familyQ_coeff_sign (n : ℕ) :
    let q := familyQ (List.replicate n (1 : ℝ))
    0 < q.coeff 0 ∧ ∀ j : ℕ, 0 ≤ (-1 : ℝ)^j * q.coeff j := by
  induction n with
  | zero =>
    simp only [List.replicate_zero, familyQ]
    refine ⟨by simp, fun j => ?_⟩
    cases j <;> simp [coeff_one]
  | succ n ih =>
    let q := familyQ (List.replicate n (1 : ℝ))
    change 0 < q.coeff 0 ∧ ∀ j : ℕ, 0 ≤ (-1 : ℝ)^j * q.coeff j at ih
    simp only [List.replicate_succ, familyQ, mul_one]
    change 0 < ((C 2 - X) * q - q.divX).coeff 0 ∧
      ∀ j : ℕ, 0 ≤ (-1 : ℝ)^j * ((C 2 - X) * q - q.divX).coeff j
    have h₀ : 0 < ((C 2 - X) * q - q.divX).coeff 0 := by
      simp only [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul_zero, sub_zero, coeff_divX]
      have h₁ := ih.2 1
      norm_num at h₁
      linarith [ih.1]
    refine ⟨h₀, fun j => ?_⟩
    cases j with
    | zero => simpa using h₀.le
    | succ j =>
      simp only [sub_mul, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_divX]
      have hprev := ih.2 j
      have hcur := ih.2 (j+1)
      have hnext := ih.2 (j+1+1)
      simp only [pow_succ, mul_neg, mul_one] at hcur hnext ⊢
      linarith

/-- The unperturbed polynomial takes a strictly positive value at the
coalescing boundary point 1. -/
theorem family_one_pos (n : ℕ) : 0 < (family (List.replicate n (1 : ℝ))).eval 1 := by
  cases n with
  | zero => simp [family, familyQ]
  | succ n =>
    let q := familyQ (List.replicate n (1 : ℝ))
    have hp : 0 < q.coeff 0 := (familyQ_coeff_sign n).1
    have hr := congrArg (Polynomial.eval (1 : ℝ)) (divX_mul_X_add q)
    simp only [eval_add, eval_mul, eval_X, mul_one, eval_C] at hr
    simp only [family, List.replicate_succ, familyQ, mul_one, eval_mul, eval_X, one_mul,
      eval_sub, eval_C]
    change 0 < (2 - 1) * q.eval 1 - q.divX.eval 1
    linarith

end SchoenbergStarter.Crossing
