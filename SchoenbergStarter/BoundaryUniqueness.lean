import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

/-! Recovering a normalized factor from its product's first coefficients at zero. -/

open Polynomial

namespace SchoenbergStarter.Boundary

variable {K : Type*} [Field K]

private theorem X_pow_dvd_of_le_multiplicity (P : K[X]) {n : ℕ}
    (h : n ≤ P.rootMultiplicity 0) : X ^ n ∣ P := by
  simpa only [map_zero, sub_zero] using
    (pow_dvd_pow (X - C (0 : K)) h).trans (P.pow_rootMultiplicity_dvd 0)

variable [CharZero K]

/-- A critical point of order at least m forces the normalized product
to agree with the constant one in degrees zero through m. -/
theorem jet_of_critical_multiplicity (m : ℕ) (P : K[X]) (h0 : P.eval 0 = 1)
    (hcrit : m ≤ P.derivative.rootMultiplicity 0) : X ^ (m+1) ∣ P-1 := by
  have hcoeff := X_pow_dvd_iff.mp (X_pow_dvd_of_le_multiplicity P.derivative hcrit)
  apply X_pow_dvd_iff.mpr
  intro j hj
  cases j with
  | zero => simp [coeff_zero_eq_eval_zero, h0]
  | succ i =>
      have h := hcoeff i (by omega)
      rw [coeff_derivative] at h
      have hi : (i : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero i
      simpa [coeff_sub, coeff_one] using (mul_eq_zero.mp h).resolve_right hi

/-- The first nonconstant coefficient of a polynomial determines the exact
multiplicity of its derivative at the origin. -/
theorem critical_multiplicity_of_jet (m : ℕ) (P : K[X])
    (hjet : X ^ (m+1) ∣ P-1) (hlead : P.coeff (m+1) ≠ 0) :
    P.derivative.rootMultiplicity 0 = m := by
  have hm : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  have hlast : P.derivative.coeff m ≠ 0 := by
    rw [coeff_derivative]
    exact mul_ne_zero hlead hm
  have hD : P.derivative ≠ 0 := by
    intro he
    exact hlast (by simp [he])
  have hlow : X ^ m ∣ P.derivative := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have h := X_pow_dvd_iff.mp hjet (j+1) (by omega)
    have hp : P.coeff (j+1) = 0 := by simpa [coeff_sub, coeff_one] using h
    rw [coeff_derivative, hp, zero_mul]
  apply le_antisymm
  · apply (rootMultiplicity_le_iff hD 0 m).mpr
    simpa only [map_zero, sub_zero] using
      (fun hd : X ^ (m+1) ∣ P.derivative => hlast (X_pow_dvd_iff.mp hd m (by omega)))
  · apply (le_rootMultiplicity_iff hD).mpr
    simpa only [map_zero, sub_zero] using hlow

/-- A normalized factor of degree at most m is uniquely determined by
the first m positive coefficients of its product with B, provided B(0)=1. -/
theorem normalized_factor_unique (m : ℕ) (A S B : K[X])
    (hA0 : A.eval 0 = 1) (hB0 : B.eval 0 = 1)
    (hA : A.natDegree ≤ m) (hS : S.natDegree ≤ m)
    (hjet : X ^ (m+1) ∣ S*B-1) (hcrit : m ≤ (A*B).derivative.rootMultiplicity 0) :
    A = S := by
  have ha := jet_of_critical_multiplicity m (A*B) (by simp [hA0, hB0]) hcrit
  have hdiff : X ^ (m+1) ∣ (A-S)*B := by
    rw [show (A-S)*B = (A*B-1) - (S*B-1) by ring]
    exact dvd_sub ha hjet
  by_contra hne
  have hn : A-S ≠ 0 := sub_ne_zero.mpr hne
  have hb : B ≠ 0 := by
    intro h
    simp [h] at hB0
  have hBmult : B.rootMultiplicity 0 = 0 :=
    rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, hB0])
  have hprod : m+1 ≤ ((A-S)*B).rootMultiplicity 0 := by
    apply (le_rootMultiplicity_iff (mul_ne_zero hn hb)).mpr
    simpa only [map_zero, sub_zero] using hdiff
  rw [rootMultiplicity_mul (mul_ne_zero hn hb), hBmult, add_zero] at hprod
  have hdeg := natDegree_le_of_dvd (X_pow_dvd_of_le_multiplicity (A-S) hprod) hn
  rw [natDegree_X_pow] at hdeg
  have hupper := (natDegree_sub_le A S).trans (max_le hA hS)
  omega

end SchoenbergStarter.Boundary
