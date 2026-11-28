import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! A real polynomial whose imaginary part on the circle has prescribed zeros. -/
noncomputable section
open Polynomial
open scoped ComplexConjugate

namespace SchoenbergStarter.Crossing

/-- The auxiliary polynomial obtained by adjoining the real parts of the desired nodes. -/
def familyQ : List ℝ → ℝ[X]
  | [] => 1
  | c :: L => (C (2*c) - X) * familyQ L - (familyQ L).divX

/-- The factor X normalizes the polynomial to zero at the origin. -/
def family (L : List ℝ) : ℝ[X] := X * familyQ L

@[simp] theorem family_eval_zero (L : List ℝ) : (family L).eval 0 = 0 := by
  simp [family]

private theorem familyQ_degree (L : List ℝ) :
    (familyQ L).natDegree = L.length ∧ familyQ L ≠ 0 := by
  induction L with
  | nil => simp [familyQ]
  | cons c L ih =>
    have hdeg : (C (2*c) - X : ℝ[X]).natDegree = 1 := by
      rw [← neg_sub (X : ℝ[X]) (C (2*c)), natDegree_neg, natDegree_X_sub_C]
    have hne : (C (2*c) - X : ℝ[X]) ≠ 0 := by
      intro hh
      rw [hh, natDegree_zero] at hdeg
      omega
    have hmul : ((C (2*c) - X) * familyQ L).natDegree = 1+L.length := by
      rw [natDegree_mul hne ih.2, hdeg, ih.1]
    have hdiv : (familyQ L).divX.natDegree ≤ L.length := natDegree_divX_le.trans_eq ih.1
    have htotal : (familyQ (c::L)).natDegree = (c::L).length := by
      rw [familyQ, natDegree_sub_eq_left_of_natDegree_lt (by omega : (familyQ L).divX.natDegree <
        ((C (2*c) - X) * familyQ L).natDegree), hmul, List.length_cons]
      omega
    exact ⟨htotal, fun h => by simp [h] at htotal⟩

theorem family_natDegree (L : List ℝ) : (family L).natDegree = L.length+1 := by
  rw [family, natDegree_X_mul (familyQ_degree L).2, (familyQ_degree L).1]

theorem family_ne_zero (L : List ℝ) : family L ≠ 0 := by
  exact mul_ne_zero X_ne_zero (familyQ_degree L).2

private theorem family_step (c : ℝ) (L : List ℝ) :
    family (c::L) = (C (2*c)-X)*family L - familyQ L + C ((familyQ L).coeff 0) := by
  simp only [family, familyQ]
  linear_combination -(X_mul_divX_add (familyQ L))

/-- On the unit circle one step multiplies the imaginary part by the real
factor 2(c−Re z); the discarded constant is real. -/
theorem family_step_eval (c : ℝ) (L : List ℝ) (z : ℂ) (hz : ‖z‖=1) :
    (family (c::L)).eval₂ Complex.ofRealHom z =
      (↑(2*(c-z.re)) : ℂ) * (family L).eval₂ Complex.ofRealHom z + ↑((familyQ L).coeff 0) := by
  have hnorm : conj z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hq : conj z * (family L).eval₂ Complex.ofRealHom z = (familyQ L).eval₂ Complex.ofRealHom z := by
    rw [family, eval₂_mul, eval₂_X, ← mul_assoc, hnorm, one_mul]
  have hreal := Complex.add_conj z
  push_cast at hreal ⊢
  rw [family_step]
  simp only [eval₂_add, eval₂_sub, eval₂_C, eval₂_mul, eval₂_X, Complex.ofRealHom_eq_coe,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination - (family L).eval₂ Complex.ofRealHom z * hreal + hq

theorem family_im (L : List ℝ) (z : ℂ) (hz : ‖z‖=1) :
    ((family L).eval₂ Complex.ofRealHom z).im =
      z.im * (L.map (fun c => 2*(c-z.re))).prod := by
  induction L with
  | nil => simp [family, familyQ]
  | cons c L ih =>
    rw [family_step_eval c L z hz]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, List.map_cons, List.prod_cons, ih]
    ring

private theorem familyQ_coeff_continuous (n : ℕ) (c : Fin n → ℝ → ℝ)
    (hc : ∀ j, Continuous (c j)) (k : ℕ) :
    Continuous (fun t => (familyQ (List.ofFn (fun j => c j t))).coeff k) := by
  induction n generalizing k with
  | zero => simp [familyQ, continuous_const]
  | succ n ih =>
    let L (t : ℝ) := List.ofFn (fun j : Fin n => c j.succ t)
    have hq (i : ℕ) : Continuous (fun t => (familyQ (L t)).coeff i) :=
      ih (fun j => c j.succ) (fun j => hc j.succ) i
    have hxs (i : ℕ) : Continuous (fun t => (X * familyQ (L t)).coeff i) := by
      cases i with
      | zero => simp [continuous_const]
      | succ i => simpa only [coeff_X_mul] using hq i
    have heq (t : ℝ) :
        (familyQ (List.ofFn (fun j : Fin (n+1) => c j t))).coeff k =
          2*c 0 t * (familyQ (L t)).coeff k - (X * familyQ (L t)).coeff k -
            (familyQ (L t)).coeff (k+1) := by
      rw [List.ofFn_succ, familyQ, sub_mul, coeff_sub, coeff_sub, coeff_C_mul, coeff_divX]
    simp_rw [heq]
    exact ((((continuous_const.mul (hc 0)).mul (hq k)).sub (hxs k)).sub (hq (k+1)))

/-- Evaluation is jointly continuous along any finite system of parameter curves. -/
theorem family_eval_continuous (n : ℕ) (c : Fin n → ℝ → ℝ) (hc : ∀ j, Continuous (c j))
    (u : ℝ → ℂ) (hu : Continuous u) :
    Continuous (fun t => (family (List.ofFn (fun j => c j t))).eval₂ Complex.ofRealHom (u t)) := by
  let L (t : ℝ) := List.ofFn (fun j => c j t)
  have heq (t : ℝ) : (family (L t)).eval₂ Complex.ofRealHom (u t) =
      ∑ i ∈ Finset.range (n+2), ((family (L t)).coeff i : ℂ) * u t ^ i := by
    exact eval₂_eq_sum_range' _ (by rw [family_natDegree]; simp [L]) _
  change Continuous (fun t => (family (L t)).eval₂ Complex.ofRealHom (u t))
  simp_rw [heq]
  apply continuous_finset_sum
  intro i _
  have hr : Continuous (fun t => (family (L t)).coeff i) := by
    cases i with
    | zero => simp [family, continuous_const]
    | succ i => simpa only [family, coeff_X_mul] using familyQ_coeff_continuous n c hc i
  exact (Complex.continuous_ofReal.comp hr).mul (hu.pow i)

end SchoenbergStarter.Crossing
