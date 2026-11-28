import SchoenbergStarter.BoundaryExpansion
import SchoenbergStarter.BoundaryTrinomial
import SchoenbergStarter.BoundaryUniqueness

/-! Proposition 5.2. The critical multiplicity at zero uniquely prescribes
the remaining factor, whose roots are simple and strictly inside the unit disk. -/

noncomputable section
open Polynomial

namespace SchoenbergStarter.Boundary

/-- Every normalized candidate gives a nonconstant product: it equals one at
zero and vanishes at the boundary point one. In particular the order in
Proposition 5.2 is the ordinary multiplicity of a nonzero derivative. -/
theorem normalized_product_derivative_ne_zero (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k)
    (A : ℂ[X]) (hA : A.eval 0 = 1) : (A * boundaryFactor m k).derivative ≠ 0 := by
  intro h
  have hc := eq_C_of_derivative_eq_zero h
  have h₀ := congrArg (Polynomial.eval (0 : ℂ)) hc
  have h₁ := congrArg (Polynomial.eval (1 : ℂ)) hc
  have hb : (boundaryFactor m k).eval 1 = 0 := by
    simp [boundaryFactor, zero_pow (by omega : k - 1 ≠ 0)]
  rw [eval_mul, hA, boundaryFactor_eval_zero m k hm hk, mul_one, eval_C] at h₀
  rw [eval_mul, hb, mul_zero, eval_C] at h₁
  exact one_ne_zero (h₀.trans h₁.symm)

/-- Proposition 5.2, with the order condition measured on the actual derivative.
The roots are counted as distinct points in the complex plane. -/
theorem prescribed_boundary_factor (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    let B := boundaryFactor m k
    let S := trinomial m k
    S.eval 0 = 1 ∧ S.natDegree = m ∧
      (∀ A : ℂ[X], A.eval 0 = 1 → A.natDegree ≤ m →
        (m ≤ (A * B).derivative.rootMultiplicity 0 ↔ A = S)) ∧
      (S * B).derivative.rootMultiplicity 0 = m ∧
      S.roots.toFinset.card = m ∧
      ∀ z : ℂ, S.IsRoot z → ‖z‖ < 1 ∧ S.rootMultiplicity z = 1 := by
  dsimp only
  have hdegree := trinomial_natDegree m k hm hk
  have hjet := trinomial_product_dvd m k hm hk
  have hlead := trinomial_product_lead m k hm hk
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hmult := critical_multiplicity_of_jet m (trinomial m k * boundaryFactor m k)
    hjet (hlead.trans_ne hk')
  refine ⟨trinomial_eval_zero m k hm, hdegree, ?_, hmult, trinomial_root_geometry m k hm hk⟩
  intro A hA0 hdeg
  constructor
  · exact normalized_factor_unique m A (trinomial m k) (boundaryFactor m k) hA0
      (boundaryFactor_eval_zero m k hm hk) hdeg hdegree.le hjet
  · rintro rfl
    exact hmult.ge

end SchoenbergStarter.Boundary
