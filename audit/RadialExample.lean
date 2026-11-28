import SchoenbergStarter.RadialPolynomial

/-! A noncollinear example with a triple genuine critical point and two different source radii. -/
noncomputable section
open Polynomial

namespace SchoenbergStarter.Audit

def radialExample : ℂ[X] := (X ^ 2 - 1) * (X ^ 2 + 4) ^ 4

theorem radialExample_hypotheses :
    let p := radialExample
    p.natDegree = 10 ∧
    p.derivative = 10 * X ^ 3 * (X ^ 2 + 4) ^ 3 ∧
    p.eval 0 ≠ 0 ∧ p.derivative.rootMultiplicity 0 = 3 ∧
    (1 : ℂ) ∈ p.roots ∧ (2 * Complex.I : ℂ) ∈ p.roots ∧
    ‖(1 : ℂ) - 0‖ = 1 ∧ ‖(2 * Complex.I : ℂ) - 0‖ = 2 := by
  dsimp only
  have heval : radialExample.eval 0 ≠ 0 := by norm_num [radialExample]
  have hp : radialExample ≠ 0 := fun h => heval (by simp [h])
  have hd : radialExample.derivative = 10 * X ^ 3 * (X ^ 2 + 4) ^ 3 := by
    have h4 : derivative (4 : ℂ[X]) = 0 := by exact derivative_natCast (n := 4)
    simp only [radialExample, derivative_mul, derivative_pow, derivative_X, derivative_one,
      derivative_sub, derivative_add, h4, C_eq_natCast]
    ring
  have hrest : (10 * (X ^ 2 + 4) ^ 3 : ℂ[X]).eval 0 ≠ 0 := by norm_num
  have hrest0 : (10 * (X ^ 2 + 4) ^ 3 : ℂ[X]) ≠ 0 := fun h => hrest (by simp [h])
  refine ⟨?_, hd, heval, ?_, ?_, ?_, by simp, by simp⟩
  · unfold radialExample
    have ha : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by
      simpa using (natDegree_X_pow_sub_C (R := ℂ) (n := 2) (r := 1))
    have hb : (X ^ 2 + 4 : ℂ[X]).natDegree = 2 := by
      simpa only [map_ofNat] using (natDegree_X_pow_add_C (R := ℂ) (n := 2) (r := 4))
    rw [natDegree_mul (fun h => by simp [h] at ha) (pow_ne_zero _ (fun h => by simp [h] at hb)),
      natDegree_pow, ha, hb]
  · rw [hd, show (10 * X ^ 3 * (X ^ 2 + 4) ^ 3 : ℂ[X]) =
        (10 * (X ^ 2 + 4) ^ 3) * (X - C 0) ^ 3 by simp; ring,
      rootMultiplicity_mul_X_sub_C_pow hrest0,
      rootMultiplicity_eq_zero (show ¬IsRoot (10 * (X ^ 2 + 4) ^ 3 : ℂ[X]) (0 : ℂ) from hrest), zero_add]
  · rw [mem_roots hp]
    norm_num [radialExample, Polynomial.IsRoot]
  · rw [mem_roots hp]
    norm_num [radialExample, Polynomial.IsRoot, mul_pow, Complex.I_sq]

/-- For this concrete degree-ten polynomial the derivative multiplicity correction
leaves a strictly positive residual. -/
theorem radialExample_strict : polynomialCorrection radialExample < polynomialDeficit radialExample := by
  obtain ⟨hd, _, hw, hm, h1, hI, d1, dI⟩ := radialExample_hypotheses
  have hn : 2 ≤ radialExample.natDegree := by omega
  have hr : 2 ≤ radialExample.derivative.rootMultiplicity 0 := by omega
  apply (polynomial_corrected_schoenberg radialExample hn).lt_of_ne
  intro h
  have H1 := polynomial_roots_equidistant_of_equality radialExample hn 0 hw hr h.symm h1
  have HI := polynomial_roots_equidistant_of_equality radialExample hn 0 hw hr h.symm hI
  have impossible := H1.trans HI.symm
  rw [d1, dI] at impossible
  norm_num at impossible

end SchoenbergStarter.Audit
