import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! Counting the real boundary values of z N(z)/P(z) by a single polynomial. -/
open Polynomial Complex
open scoped ComplexConjugate BigOperators
noncomputable section

namespace SchoenbergStarter.Crossing

/-- Reflection to a prescribed degree, allowing leading zero coefficients. -/
private def reflected (h : ℕ) (Q : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (h+1), C (conj (Q.coeff j)) * X^(h-j)

private theorem reflected_degree (h : ℕ) (Q : ℂ[X]) : (reflected h Q).natDegree ≤ h := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (by simp)

private theorem reflected_eval (h : ℕ) (Q : ℂ[X]) (hQ : Q.natDegree ≤ h)
    (z : ℂ) (hz : ‖z‖ = 1) : (reflected h Q).eval z = z^h * conj (Q.eval z) := by
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  rw [eval_eq_sum_range' (by omega : Q.natDegree < h+1), map_sum, Finset.mul_sum]
  simp only [reflected, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Complex.inv_eq_conj hz]
  nth_rw 2 [← Nat.sub_add_cancel hj']
  rw [pow_add, inv_pow]
  field_simp

private def crossingPolynomial (B : ℕ) (N P : ℂ[X]) :=
  N * reflected B P - P * reflected (B-2) N

private theorem crossingPolynomial_degree (B : ℕ) (N P : ℂ[X]) (hB : 2 ≤ B)
    (hN : N.natDegree ≤ B-2) (hP : P.natDegree = B) :
    (crossingPolynomial B N P).natDegree ≤ 2*B-2 := by
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_mul_le_of_le hN (reflected_degree B P)).trans (by omega : B-2+B ≤ 2*B-2)
  · exact (natDegree_mul_le_of_le hP.le (reflected_degree (B-2) N)).trans (by omega : B+(B-2) ≤ 2*B-2)

private theorem crossingPolynomial_zero_iff (B : ℕ) (N P : ℂ[X]) (hB : 2 ≤ B)
    (hN : N.natDegree ≤ B-2) (hP : P.natDegree = B) (z : ℂ) (hz : ‖z‖ = 1)
    (hQ : P.eval z ≠ 0) :
    (crossingPolynomial B N P).eval z = 0 ↔ (z * N.eval z / P.eval z).im = 0 := by
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have hQc : conj (P.eval z) ≠ 0 := (_root_.map_ne_zero _).mpr hQ
  have hr : z^B = z^(B-2)*z^2 := by rw [← pow_add, Nat.sub_add_cancel hB]
  simp only [crossingPolynomial, eval_sub, eval_mul, reflected_eval _ _ hP.le z hz,
    reflected_eval _ _ hN z hz, hr]
  rw [show N.eval z * (z ^ (B - 2) * z ^ 2 * conj (P.eval z)) -
       P.eval z * (z ^ (B - 2) * conj (N.eval z)) =
       z^(B-2)*(N.eval z * z^2 * conj (P.eval z) - P.eval z * conj (N.eval z)) by ring,
      mul_eq_zero, or_iff_right (pow_ne_zero _ hz0), sub_eq_zero, ← Complex.conj_eq_iff_im,
      map_div₀, map_mul, ← Complex.inv_eq_conj hz]
  field_simp [hz0, hQ, hQc]
  constructor <;> intro h <;> linear_combination -h

/-- Set of all real crossings is contained in the roots of a single nonzero polynomial. -/
theorem real_crossings_bounded (B : ℕ) (N P : ℂ[X]) (hB : 2 ≤ B)
    (hN : N.natDegree ≤ B-2) (hP : P.natDegree = B)
    (hPcircle : ∀ z : ℂ, ‖z‖ = 1 → P.eval z ≠ 0)
    (hcomplex : ∃ z : ℂ, ‖z‖ = 1 ∧ (z*N.eval z/P.eval z).im ≠ 0) :
    ∃ t : Finset ℂ, t.card ≤ 2*B-2 ∧
      ∀ z : ℂ, ‖z‖=1 → (z*N.eval z/P.eval z).im=0 → z∈t := by
  classical
  let D := crossingPolynomial B N P
  obtain ⟨v,hv,hv'⟩ := hcomplex
  have hD : D ≠ 0 := by
    intro he
    apply hv'
    apply (crossingPolynomial_zero_iff B N P hB hN hP v hv (hPcircle v hv)).mp
    change D.eval v = 0
    simp [he]
  refine ⟨D.roots.toFinset, ?_, ?_⟩
  · exact (Multiset.toFinset_card_le _).trans (D.card_roots'.trans (crossingPolynomial_degree B N P hB hN hP))
  · intro z hz hr
    rw [Multiset.mem_toFinset, mem_roots hD]
    exact (crossingPolynomial_zero_iff B N P hB hN hP z hz (hPcircle z hz)).mpr hr

/-- Each set of distinct nonnegative real crossings omits a negative real crossing. -/
theorem nonnegative_crossings_card_le (B : ℕ) (N P : ℂ[X]) (hB : 2 ≤ B)
    (hN : N.natDegree ≤ B-2) (hP : P.natDegree = B)
    (hPcircle : ∀ z : ℂ, ‖z‖=1 → P.eval z ≠ 0)
    (hcomplex : ∃ z : ℂ, ‖z‖=1 ∧ (z*N.eval z/P.eval z).im ≠ 0)
    (hneg : ∃ z : ℂ, ‖z‖=1 ∧ (z*N.eval z/P.eval z).im=0 ∧ (z*N.eval z/P.eval z).re<0)
    (s : Finset ℂ) (hs : ∀ z∈s, ‖z‖=1 ∧ (z*N.eval z/P.eval z).im=0 ∧ 0≤(z*N.eval z/P.eval z).re) :
    s.card ≤ 2*B-3 := by
  classical
  obtain ⟨t,hcard,ht⟩ := real_crossings_bounded B N P hB hN hP hPcircle hcomplex
  obtain ⟨v,hv,hi,hr⟩ := hneg
  have hvnot : v ∉ s := fun hv' => hr.not_ge (hs v hv').2.2
  have hsub : insert v s ⊆ t := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzs
    · exact ht _ hv hi
    · exact ht z (hs z hzs).1 (hs z hzs).2.1
  have hc := (Finset.card_le_card hsub).trans hcard
  rw [Finset.card_insert_of_notMem hvnot] at hc
  omega

/-- The actual set of crossings is finite and satisfies the sharp upper estimate. -/
theorem nonnegative_boundary_set_bound (B : ℕ) (N P : ℂ[X]) (hB : 2 ≤ B)
    (hN : N.natDegree ≤ B-2) (hP : P.natDegree = B)
    (hPcircle : ∀ z : ℂ, ‖z‖=1 → P.eval z ≠ 0)
    (hcomplex : ∃ z : ℂ, ‖z‖=1 ∧ (z*N.eval z/P.eval z).im ≠ 0)
    (hneg : ∃ z : ℂ, ‖z‖=1 ∧ (z*N.eval z/P.eval z).im=0 ∧ (z*N.eval z/P.eval z).re<0) :
    let S := {z : ℂ | ‖z‖=1 ∧ (z*N.eval z/P.eval z).im=0 ∧ 0≤(z*N.eval z/P.eval z).re}
    S.Finite ∧ S.ncard ≤ 2*B-3 := by
  classical
  dsimp only
  obtain ⟨t,_,ht⟩ := real_crossings_bounded B N P hB hN hP hPcircle hcomplex
  have hf : {z : ℂ | ‖z‖=1 ∧ (z*N.eval z/P.eval z).im=0 ∧ 0≤(z*N.eval z/P.eval z).re}.Finite :=
    t.finite_toSet.subset (fun z hz => ht z hz.1 hz.2.1)
  refine ⟨hf, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hf]
  exact nonnegative_crossings_card_le B N P hB hN hP hPcircle hcomplex hneg hf.toFinset
    (fun _ h => hf.mem_toFinset.mp h)

end SchoenbergStarter.Crossing
