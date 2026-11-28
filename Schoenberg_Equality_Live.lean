import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Rotate
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equality in the multiplicity-corrected Schoenberg inequality

Latchezar P. Tomov. Single-file companion for Lean 4.24.0 and mathlib commit
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

The proof sections below follow the dependency order of the modular project.
Search for these declarations to jump directly to the principal results.

* `SchoenbergStarter.polynomial_equality_iff` — Theorem 1.1.
* `SchoenbergStarter.Crossing.sharp_boundary_count` — Proposition 5.1.
* `SchoenbergStarter.Boundary.prescribed_boundary_factor` — Proposition 5.2.

The applications include polygonal isoperimetry, zero-output dynamics and positive feedback. The final sections contain the worked examples. The final commands report the
axioms used by the main theorems and by the examples.
-/

/-! ## PolynomialGeometry.Source -/

section

/-!
# Source polynomials and logarithmic derivatives

This file proves the polynomial identities underlying Section 2 of
*Polynomial Geometry and Structured Discrete Dynamics*.  A source weight
is an arbitrary field element in the algebraic statements. Positivity is
only used where explicitly stated. No compression characteristic-polynomial
or strict spectral assertion is assumed as a structure field.
-/

open scoped BigOperators
open Polynomial

namespace PolynomialGeometry.Source

variable {ι 𝕜 : Type*} [DecidableEq ι] [Field 𝕜]

noncomputable def support (s : Finset ι) (α : ι → 𝕜) : 𝕜[X] :=
  ∏ i ∈ s, (X - C (α i))

noncomputable def rawNumerator (s : Finset ι) (α ν : ι → 𝕜) : 𝕜[X] :=
  ∑ i ∈ s, C (ν i) * support (s.erase i) α

noncomputable def mass (s : Finset ι) (ν : ι → 𝕜) : 𝕜 := ∑ i ∈ s, ν i

noncomputable def numerator (s : Finset ι) (α ν : ι → 𝕜) : 𝕜[X] :=
  C (mass s ν)⁻¹ * rawNumerator s α ν

noncomputable def sourceFunction (s : Finset ι) (α ν : ι → 𝕜) (z : 𝕜) : 𝕜 :=
  ∑ i ∈ s, ν i / (z - α i)

noncomputable def sourcePolynomial (s : Finset ι) (α : ι → 𝕜) (m : ι → ℕ) : 𝕜[X] :=
  ∏ i ∈ s, (X - C (α i)) ^ m i

noncomputable def inheritedFactor (s : Finset ι) (α : ι → 𝕜) (m : ι → ℕ) : 𝕜[X] :=
  ∏ i ∈ s, (X - C (α i)) ^ (m i - 1)

omit [DecidableEq ι] in
@[simp] theorem support_empty (α : ι → 𝕜) : support ∅ α = 1 := by
  simp [support]

@[simp] theorem support_insert (s : Finset ι) (α : ι → 𝕜) (i : ι)
    (hi : i ∉ s) : support (insert i s) α = (X - C (α i)) * support s α := by
  simp [support, hi]

theorem support_erase_mul (s : Finset ι) (α : ι → 𝕜) {i : ι} (hi : i ∈ s) :
    (X - C (α i)) * support (s.erase i) α = support s α := by
  exact Finset.mul_prod_erase s (fun j => X - C (α j)) hi

omit [DecidableEq ι] in
@[simp] theorem support_eval (s : Finset ι) (α : ι → 𝕜) (z : 𝕜) :
    (support s α).eval z = ∏ i ∈ s, (z - α i) := by
  simp [support, eval_prod]

omit [DecidableEq ι] in
theorem support_eval_nonzero (s : Finset ι) (α : ι → 𝕜) (z : 𝕜)
    (hz : ∀ i ∈ s, z ≠ α i) : (support s α).eval z ≠ 0 := by
  rw [support_eval]
  exact Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hz i hi)

omit [DecidableEq ι] in
theorem support_eval_at_source (s : Finset ι) (α : ι → 𝕜) {i : ι} (hi : i ∈ s) :
    (support s α).eval (α i) = 0 := by
  rw [support_eval]
  exact Finset.prod_eq_zero hi (sub_self _)

theorem rawNumerator_eval_at_source (s : Finset ι) (α ν : ι → 𝕜)
    {i : ι} (hi : i ∈ s) :
    (rawNumerator s α ν).eval (α i) = ν i * (support (s.erase i) α).eval (α i) := by
  classical
  simp only [rawNumerator, eval_finset_sum, eval_mul, eval_C]
  apply Finset.sum_eq_single_of_mem i hi
  intro j hj hji
  have his : i ∈ s.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩
  rw [support_eval_at_source _ _ his, mul_zero]

theorem numerator_eval_at_source (s : Finset ι) (α ν : ι → 𝕜)
    {i : ι} (hi : i ∈ s) :
    (numerator s α ν).eval (α i) =
      (ν i / mass s ν) * ∏ j ∈ s.erase i, (α i - α j) := by
  rw [numerator, eval_mul, eval_C, rawNumerator_eval_at_source _ _ _ hi, support_eval]
  ring

theorem numerator_ne_zero_at_source (s : Finset ι) (α ν : ι → 𝕜)
    (hα : Set.InjOn α s) (hn : mass s ν ≠ 0) {i : ι} (hi : i ∈ s)
    (hν : ν i ≠ 0) : (numerator s α ν).eval (α i) ≠ 0 := by
  rw [numerator_eval_at_source _ _ _ hi]
  refine mul_ne_zero (div_ne_zero hν hn) (Finset.prod_ne_zero_iff.mpr ?_)
  intro j hj
  exact sub_ne_zero.mpr fun hij => (Finset.mem_erase.mp hj).1 (hα (Finset.mem_of_mem_erase hj) hi hij.symm)

theorem rawNumerator_eq_support_mul_sourceFunction
    (s : Finset ι) (α ν : ι → 𝕜) (z : 𝕜) (hz : ∀ i ∈ s, z ≠ α i) :
    (rawNumerator s α ν).eval z = (support s α).eval z * sourceFunction s α ν z := by
  classical
  simp only [rawNumerator, sourceFunction, eval_finset_sum, eval_mul, eval_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hp := congrArg (fun p : 𝕜[X] => p.eval z) (support_erase_mul s α hi)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hp
  rw [← hp]
  field_simp [sub_ne_zero.mpr (hz i hi)]

theorem sourceFunction_eq_normalized_numerator
    (s : Finset ι) (α ν : ι → 𝕜) (z : 𝕜)
    (hn : mass s ν ≠ 0) (hz : ∀ i ∈ s, z ≠ α i) :
    sourceFunction s α ν z = mass s ν * (numerator s α ν).eval z / (support s α).eval z := by
  have hp := support_eval_nonzero s α z hz
  rw [numerator, eval_mul, eval_C, rawNumerator_eq_support_mul_sourceFunction s α ν z hz]
  field_simp

theorem rawNumerator_insert (s : Finset ι) (α ν : ι → 𝕜)
    {i : ι} (hi : i ∉ s) :
    rawNumerator (insert i s) α ν =
      C (ν i) * support s α + (X - C (α i)) * rawNumerator s α ν := by
  classical
  rw [rawNumerator, Finset.sum_insert hi]
  simp only [Finset.erase_insert hi]
  congr 1
  rw [rawNumerator, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
  rw [Finset.erase_insert_of_ne hji.symm, support_insert _ _ i (by simp [hi])]
  ring

omit [DecidableEq ι] in
theorem sourcePolynomial_factor (s : Finset ι) (α : ι → 𝕜) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) :
    sourcePolynomial s α m = support s α * inheritedFactor s α m := by
  unfold sourcePolynomial support inheritedFactor
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hmi := hm i hi
  rw [← pow_succ']
  congr 1
  omega

theorem derivative_sourcePolynomial (s : Finset ι) (α : ι → 𝕜) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) :
    (sourcePolynomial s α m).derivative =
      rawNumerator s α (fun i => (m i : 𝕜)) * inheritedFactor s α m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sourcePolynomial, rawNumerator]
  | @insert i s hi ih =>
    have hms : ∀ j ∈ s, 0 < m j := fun j hj => hm j (Finset.mem_insert_of_mem hj)
    have hmi : 0 < m i := hm i (Finset.mem_insert_self i s)
    have hpow : (X - C (α i) : 𝕜[X]) ^ m i =
        (X - C (α i)) * (X - C (α i)) ^ (m i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hprod : sourcePolynomial (insert i s) α m =
        (X - C (α i)) ^ m i * sourcePolynomial s α m := by simp [sourcePolynomial, hi]
    rw [hprod, derivative_mul, derivative_pow, derivative_X_sub_C, mul_one, ih hms,
      rawNumerator_insert _ _ _ hi, sourcePolynomial_factor s α m hms, hpow]
    simp only [inheritedFactor, Finset.prod_insert hi]
    ring

theorem inherited_derivative_identity (s : Finset ι) (α : ι → 𝕜) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (hn : mass s (fun i => (m i : 𝕜)) ≠ 0) :
    (sourcePolynomial s α m).derivative =
      C (mass s (fun i => (m i : 𝕜))) * numerator s α (fun i => (m i : 𝕜)) *
        inheritedFactor s α m := by
  rw [derivative_sourcePolynomial s α m hm]
  simp [numerator, ← mul_assoc, ← C_mul, hn]

omit [DecidableEq ι] in
theorem support_monic (s : Finset ι) (α : ι → 𝕜) : (support s α).Monic := by
  exact monic_prod_of_monic s _ fun i _ => monic_X_sub_C (α i)

omit [DecidableEq ι] in
@[simp] theorem support_natDegree (s : Finset ι) (α : ι → 𝕜) :
    (support s α).natDegree = s.card := by
  simp [support]

theorem rawNumerator_natDegree_le (s : Finset ι) (α ν : ι → 𝕜) :
    (rawNumerator s α ν).natDegree ≤ s.card - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  calc
    (C (ν i) * support (s.erase i) α).natDegree ≤ (support (s.erase i) α).natDegree :=
      natDegree_C_mul_le _ _
    _ = s.card - 1 := by rw [support_natDegree, Finset.card_erase_of_mem hi]

theorem rawNumerator_top_coeff (s : Finset ι) (α ν : ι → 𝕜) :
    (rawNumerator s α ν).coeff (s.card - 1) = mass s ν := by
  simp only [rawNumerator, finset_sum_coeff, coeff_C_mul, mass]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : (support (s.erase i) α).natDegree = s.card - 1 := by
    rw [support_natDegree, Finset.card_erase_of_mem hi]
  rw [← hd, (support_monic (s.erase i) α).coeff_natDegree, mul_one]

theorem numerator_isMonicOfDegree (s : Finset ι) (α ν : ι → 𝕜)
    (hn : mass s ν ≠ 0) :
    (numerator s α ν).IsMonicOfDegree (s.card - 1) := by
  apply (isMonicOfDegree_iff _ _).mpr
  constructor
  · exact (natDegree_C_mul_le _ _).trans (rawNumerator_natDegree_le s α ν)
  · rw [numerator, coeff_C_mul, rawNumerator_top_coeff]
    exact inv_mul_cancel₀ hn

omit [DecidableEq ι] in
theorem inheritedFactor_eval_zero_iff (s : Finset ι) (α : ι → 𝕜)
    (m : ι → ℕ) (z : 𝕜) :
    (inheritedFactor s α m).eval z = 0 ↔ ∃ i ∈ s, 1 < m i ∧ z = α i := by
  simp only [inheritedFactor, eval_prod, eval_pow, eval_sub, eval_X, eval_C,
    Finset.prod_eq_zero_iff, pow_eq_zero_iff', sub_eq_zero]
  constructor
  · rintro ⟨i, hi, hzi, hmi⟩
    exact ⟨i, hi, by omega, hzi⟩
  · rintro ⟨i, hi, hmi, hzi⟩
    exact ⟨i, hi, hzi, by omega⟩

/-- Exact separation of genuine critical roots and the inherited roots. -/
theorem derivative_eval_zero_iff (s : Finset ι) (α : ι → 𝕜) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (hn : mass s (fun i => (m i : 𝕜)) ≠ 0) (z : 𝕜) :
    (sourcePolynomial s α m).derivative.eval z = 0 ↔
      (numerator s α (fun i => (m i : 𝕜))).eval z = 0 ∨
        ∃ i ∈ s, 1 < m i ∧ z = α i := by
  rw [inherited_derivative_identity s α m hm hn]
  simp only [eval_mul, eval_C, mul_eq_zero, hn, false_or]
  rw [inheritedFactor_eval_zero_iff]

section FormalMoments

/-- Substitute `w - X` in a polynomial. This orientation makes the
coefficients of each reciprocal source factor exactly its positive powers. -/
noncomputable def reflectedTaylor (w : 𝕜) : 𝕜[X] →+* PowerSeries 𝕜 :=
  Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C w - PowerSeries.X)

@[simp] theorem reflectedTaylor_C (w a : 𝕜) :
    reflectedTaylor w (C a) = PowerSeries.C a := by simp [reflectedTaylor]

@[simp] theorem reflectedTaylor_factor (w a : 𝕜) :
    reflectedTaylor w (X - C a) = PowerSeries.C (w - a) - PowerSeries.X := by
  simp [reflectedTaylor]
  ring

noncomputable def reciprocalSourceSeries (w a : 𝕜) : PowerSeries 𝕜 := by
  classical
  exact if h : w ≠ a then
    PowerSeries.invUnitsSub (Units.mk0 (w - a) (sub_ne_zero.mpr h)) else 0

@[simp] theorem reciprocalSourceSeries_coeff (w a : 𝕜) (h : w ≠ a) (k : ℕ) :
    PowerSeries.coeff k (reciprocalSourceSeries w a) = 1 / (w - a) ^ (k + 1) := by
  simp [reciprocalSourceSeries, h, one_divp]

theorem reciprocalSourceSeries_mul (w a : 𝕜) (h : w ≠ a) :
    reciprocalSourceSeries w a * (PowerSeries.C (w - a) - PowerSeries.X) = 1 := by
  simpa only [reciprocalSourceSeries, dif_pos h, Units.val_mk0] using
    PowerSeries.invUnitsSub_mul_sub (Units.mk0 (w - a) (sub_ne_zero.mpr h))

/-- The formal expansion of the source function at `w - X`. -/
noncomputable def momentSeries (s : Finset ι) (α ν : ι → 𝕜) (w : 𝕜) : PowerSeries 𝕜 :=
  ∑ i ∈ s, PowerSeries.C (ν i) * reciprocalSourceSeries w (α i)

omit [DecidableEq ι] in
theorem momentSeries_coeff (s : Finset ι) (α ν : ι → 𝕜) (w : 𝕜)
    (hsep : ∀ i ∈ s, w ≠ α i) (k : ℕ) :
    PowerSeries.coeff k (momentSeries s α ν w) =
      ∑ i ∈ s, ν i / (w - α i) ^ (k + 1) := by
  simp only [momentSeries, map_sum, PowerSeries.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [reciprocalSourceSeries_coeff w (α i) (hsep i hi)]
  simp [div_eq_mul_inv]

theorem reflected_support_times_moments (s : Finset ι) (α ν : ι → 𝕜) (w : 𝕜)
    (hsep : ∀ i ∈ s, w ≠ α i) :
    reflectedTaylor w (support s α) * momentSeries s α ν w =
      reflectedTaylor w (rawNumerator s α ν) := by
  simp only [momentSeries, rawNumerator, map_sum, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hp := congrArg (reflectedTaylor w) (support_erase_mul s α hi)
  rw [map_mul, reflectedTaylor_factor] at hp
  rw [← hp]
  have hinv := reciprocalSourceSeries_mul w (α i) (hsep i hi)
  rw [reflectedTaylor_C]
  calc
    _ = PowerSeries.C (ν i) *
        (reciprocalSourceSeries w (α i) * (PowerSeries.C (w - α i) - PowerSeries.X)) *
        reflectedTaylor w (support (s.erase i) α) := by ring
    _ = _ := by rw [hinv]; simp

omit [DecidableEq ι] in
theorem reflected_support_isUnit (s : Finset ι) (α : ι → 𝕜) (w : 𝕜)
    (hsep : ∀ i ∈ s, w ≠ α i) :
    IsUnit (reflectedTaylor w (support s α)) := by
  rw [support, map_prod]
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [reflectedTaylor_factor]
  apply isUnit_iff_dvd_one.mpr
  refine ⟨reciprocalSourceSeries w (α i), ?_⟩
  simpa [mul_comm] using (reciprocalSourceSeries_mul w (α i) (hsep i hi)).symm

/-- Multiplicity of the numerator forces all lower reciprocal moments to
vanish. This is an algebraic coefficient proof, with no smoothness premise. -/
theorem moments_vanish_of_rawNumerator_dvd (s : Finset ι) (α ν : ι → 𝕜)
    (w : 𝕜) (r : ℕ) (hsep : ∀ i ∈ s, w ≠ α i)
    (hroot : (X - C w) ^ r ∣ rawNumerator s α ν) :
    ∀ k < r, (∑ i ∈ s, ν i / (w - α i) ^ (k + 1)) = 0 := by
  have hd := map_dvd (reflectedTaylor w) hroot
  simp only [map_pow, reflectedTaylor_factor, sub_self, map_zero, zero_sub] at hd
  rw [← neg_one_mul (PowerSeries.X : PowerSeries 𝕜), mul_pow] at hd
  have hu : IsUnit ((-1 : PowerSeries 𝕜) ^ r) := (isUnit_neg_one).pow r
  have hx : (PowerSeries.X : PowerSeries 𝕜) ^ r ∣ reflectedTaylor w (rawNumerator s α ν) :=
    hu.mul_left_dvd.mp hd
  rw [← reflected_support_times_moments s α ν w hsep] at hx
  have hm : (PowerSeries.X : PowerSeries 𝕜) ^ r ∣ momentSeries s α ν w :=
    (reflected_support_isUnit s α w hsep).dvd_mul_left.mp hx
  intro k hk
  rw [← momentSeries_coeff s α ν w hsep]
  exact PowerSeries.X_pow_dvd_iff.mp hm k hk

/-- The same moment conclusion for the normalized monic numerator `G`. -/
theorem moments_vanish_of_numerator_dvd (s : Finset ι) (α ν : ι → 𝕜)
    (w : 𝕜) (r : ℕ) (hn : mass s ν ≠ 0)
    (hsep : ∀ i ∈ s, w ≠ α i)
    (hroot : (X - C w) ^ r ∣ numerator s α ν) :
    ∀ k < r, (∑ i ∈ s, ν i / (w - α i) ^ (k + 1)) = 0 := by
  apply moments_vanish_of_rawNumerator_dvd s α ν w r hsep
  have heq : rawNumerator s α ν = C (mass s ν) * numerator s α ν := by
    simp [numerator, ← mul_assoc, ← C_mul, hn]
  rw [heq]
  exact dvd_mul_of_dvd_right hroot _

end FormalMoments

end PolynomialGeometry.Source

end

/-! ## PolynomialGeometry.PolynomialRecovery -/

section

/-! # Exact integer-mass recovery

Polynomial logarithmic derivatives are represented by their exact cleared
polynomial identity. This avoids limiting residues and makes integrality
a conclusion about the natural-number root multiplicity.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace PolynomialGeometry.PolynomialRecovery

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem derivative_power_factor (a : ℂ) (m : ℕ) (Q : ℂ[X]) :
    ((X - C a) ^ m * Q).derivative * (X - C a) =
      (X - C a) ^ m * (C (m : ℂ) * Q + (X - C a) * Q.derivative) := by
  cases m with
  | zero => simp; ring
  | succ m =>
    simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X,
      derivative_C, sub_zero, mul_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [pow_succ]
    ring

/-- Every source residue of a polynomial logarithmic derivative is exactly
the root's natural-number multiplicity. -/
theorem source_mass_eq_rootMultiplicity (α ν : ι → ℂ) (hα : Function.Injective α)
    (P : ℂ[X]) (hP : P ≠ 0)
    (hlog : P.derivative * Source.support Finset.univ α =
      P * Source.rawNumerator Finset.univ α ν) (i : ι) :
    ν i = (P.rootMultiplicity (α i) : ℂ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP (α i)
  have hQeval : Q.eval (α i) ≠ 0 := by
    simpa only [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot] using hQ
  let D : ℂ[X] := X - C (α i)
  let B := Source.support (Finset.univ.erase i) α
  let m := P.rootMultiplicity (α i)
  have hsupport : Source.support Finset.univ α = D * B :=
    (Source.support_erase_mul Finset.univ α (Finset.mem_univ i)).symm
  have hcancel : C (m : ℂ) * Q * B + D * Q.derivative * B =
      Q * Source.rawNumerator Finset.univ α ν := by
    have heq := hlog
    rw [hPQ, hsupport] at heq
    rw [← mul_assoc, derivative_power_factor] at heq
    apply mul_left_cancel₀ (pow_ne_zero m (Polynomial.X_sub_C_ne_zero (α i)))
    convert heq using 1 <;> dsimp [D, m] <;> ring
  have heval := congrArg (Polynomial.eval (α i)) hcancel
  simp only [eval_add, eval_mul, eval_C, D, eval_sub, eval_X, sub_self, zero_mul,
    ] at heval
  rw [Source.rawNumerator_eval_at_source Finset.univ α ν (Finset.mem_univ i)] at heval
  have hB : B.eval (α i) ≠ 0 := by
    apply Source.support_eval_nonzero
    intro j hj
    exact fun hij => (Finset.mem_erase.mp hj).1 (hα hij.symm)
  have hprod : (Q.eval (α i) * B.eval (α i)) * ((m : ℂ) - ν i) = 0 := by
    change (m : ℂ) * Q.eval (α i) * B.eval (α i) + 0 =
      Q.eval (α i) * (ν i * B.eval (α i)) at heval
    linear_combination heval
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hQeval hB))).symm

/-- Integer masses construct the claimed monic polynomial and its exact
logarithmic-derivative identity. -/
theorem integer_source_polynomial (α : ι → ℂ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    let P := Source.sourcePolynomial Finset.univ α m
    P.Monic ∧ P.derivative * Source.support Finset.univ α =
      P * Source.rawNumerator Finset.univ α (fun i => (m i : ℂ)) := by
  dsimp only
  constructor
  · exact Polynomial.monic_prod_of_monic _ _ (fun i _ => (Polynomial.monic_X_sub_C (α i)).pow _)
  · rw [Source.derivative_sourcePolynomial _ _ _ (fun i _ => hm i),
      Source.sourcePolynomial_factor _ _ _ (fun i _ => hm i)]
    ring

/-- Exact positive-integer criterion for a monic polynomial realization.
The statement uses equality after clearing the known source denominator. -/
theorem polynomial_realization_iff_integer_masses (α : ι → ℂ) (ν : ι → ℝ)
    (hα : Function.Injective α) (hν : ∀ i, 0 < ν i) :
    (∃ P : ℂ[X], P.Monic ∧
      P.derivative * Source.support Finset.univ α =
        P * Source.rawNumerator Finset.univ α (fun i => (ν i : ℂ))) ↔
      ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ ∀ i, ν i = (m i : ℝ) := by
  constructor
  · rintro ⟨P, hP, hlog⟩
    refine ⟨fun i => P.rootMultiplicity (α i), ?_, ?_⟩
    · intro i
      have hi := source_mass_eq_rootMultiplicity α (fun i => (ν i : ℂ)) hα P hP.ne_zero hlog i
      have hr : ν i = (P.rootMultiplicity (α i) : ℝ) := by exact_mod_cast hi
      exact_mod_cast hr ▸ hν i
    · intro i
      exact_mod_cast source_mass_eq_rootMultiplicity α (fun i => (ν i : ℂ)) hα P hP.ne_zero hlog i
  · rintro ⟨m, hm, hνm⟩
    refine ⟨Source.sourcePolynomial Finset.univ α m, ?_⟩
    simpa only [hνm, Complex.ofReal_natCast] using integer_source_polynomial α m hm

/-- The cleared identity gives the ordinary logarithmic derivative at every
point where the stated denominators are nonzero. -/
theorem logarithmic_derivative_of_identity (α ν : ι → ℂ) (P : ℂ[X])
    (hlog : P.derivative * Source.support Finset.univ α =
      P * Source.rawNumerator Finset.univ α ν)
    (z : ℂ) (hPz : P.eval z ≠ 0) (hsep : ∀ i, z ≠ α i) :
    P.derivative.eval z / P.eval z = ∑ i, ν i / (z - α i) := by
  have hs := Source.support_eval_nonzero Finset.univ α z (fun i _ => hsep i)
  have heq := congrArg (Polynomial.eval z) hlog
  simp only [eval_mul] at heq
  rw [Source.rawNumerator_eq_support_mul_sourceFunction
    Finset.univ α ν z (fun i _ => hsep i)] at heq
  apply (div_eq_iff hPz).mpr
  apply mul_right_cancel₀ hs
  simpa only [Source.sourceFunction, mul_comm, mul_left_comm, mul_assoc] using heq

/-- Equality of the logarithmic derivatives away from their finitely many
poles is equivalent to the cleared polynomial identity. -/
theorem logarithmic_derivative_iff_identity (α ν : ι → ℂ) (P : ℂ[X]) (hP : P ≠ 0) :
    (∀ z, P.eval z ≠ 0 → (∀ i, z ≠ α i) →
      P.derivative.eval z / P.eval z = ∑ i, ν i / (z - α i)) ↔
      P.derivative * Source.support Finset.univ α =
        P * Source.rawNumerator Finset.univ α ν := by
  constructor
  · intro hlog
    apply Polynomial.eq_of_infinite_eval_eq
    have hbad : ({z : ℂ | P.eval z = 0} ∪ Set.range α).Finite :=
      (Polynomial.finite_setOf_isRoot hP).union (Set.finite_range α)
    apply (Set.infinite_univ.diff hbad).mono
    intro z hz
    have hPz : P.eval z ≠ 0 := by
      intro hzero
      exact hz.2 (Or.inl hzero)
    have hsep : ∀ i, z ≠ α i := by
      intro i hi
      exact hz.2 (Or.inr ⟨i, hi.symm⟩)
    have heq := (div_eq_iff hPz).mp (hlog z hPz hsep)
    simp only [Set.mem_setOf_eq, eval_mul]
    rw [Source.rawNumerator_eq_support_mul_sourceFunction Finset.univ α ν z (fun i _ => hsep i)]
    rw [heq]
    simp only [Source.sourceFunction]
    ring
  · exact fun hlog z hPz hsep => logarithmic_derivative_of_identity α ν P hlog z hPz hsep

/-- Corollary 3.3's integer criterion, stated with the ordinary source
function rather than a cleared-denominator representation. -/
theorem logarithmic_polynomial_iff_integer_masses (α : ι → ℂ) (ν : ι → ℝ)
    (hα : Function.Injective α) (hν : ∀ i, 0 < ν i) :
    (∃ P : ℂ[X], P.Monic ∧ ∀ z, P.eval z ≠ 0 → (∀ i, z ≠ α i) →
      P.derivative.eval z / P.eval z = ∑ i, (ν i : ℂ) / (z - α i)) ↔
      ∃ m : ι → ℕ, (∀ i, 0 < m i) ∧ ∀ i, ν i = (m i : ℝ) := by
  rw [← polynomial_realization_iff_integer_masses α ν hα hν]
  constructor
  · rintro ⟨P, hP, hlog⟩
    exact ⟨P, hP, (logarithmic_derivative_iff_identity α _ P hP.ne_zero).mp hlog⟩
  · rintro ⟨P, hP, hlog⟩
    exact ⟨P, hP, (logarithmic_derivative_iff_identity α _ P hP.ne_zero).mpr hlog⟩

/-- Monicity makes a polynomial realization unique; the proof compares
root multiplicities and excludes every additional root. -/
theorem monic_realization_unique (α ν : ι → ℂ) (hα : Function.Injective α)
    (P Q : ℂ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hlogP : P.derivative * Source.support Finset.univ α =
      P * Source.rawNumerator Finset.univ α ν)
    (hlogQ : Q.derivative * Source.support Finset.univ α =
      Q * Source.rawNumerator Finset.univ α ν) : P = Q := by
  have houtside (T : ℂ[X]) (hT : T ≠ 0)
      (hlog : T.derivative * Source.support Finset.univ α =
        T * Source.rawNumerator Finset.univ α ν) (z : ℂ)
      (hz : ∀ i, z ≠ α i) : T.rootMultiplicity z = 0 := by
    apply Polynomial.rootMultiplicity_eq_zero
    intro hroot
    have hsroot := Polynomial.isRoot_of_isRoot_of_dvd_derivative_mul hT
      (show T ∣ T.derivative * Source.support Finset.univ α from
        ⟨Source.rawNumerator Finset.univ α ν, hlog⟩) hroot
    exact Source.support_eval_nonzero Finset.univ α z (fun i _ => hz i) hsroot
  have hmult : ∀ z, P.rootMultiplicity z = Q.rootMultiplicity z := by
    intro z
    by_cases hz : ∃ i, z = α i
    · obtain ⟨i, rfl⟩ := hz
      have hp := source_mass_eq_rootMultiplicity α ν hα P hP.ne_zero hlogP i
      have hq := source_mass_eq_rootMultiplicity α ν hα Q hQ.ne_zero hlogQ i
      exact_mod_cast hp.symm.trans hq
    · have hsep : ∀ i, z ≠ α i := by simpa only [not_exists] using hz
      rw [houtside P hP.ne_zero hlogP z hsep, houtside Q hQ.ne_zero hlogQ z hsep]
  have hroots : P.roots = Q.roots := by
    apply Multiset.ext.mpr
    intro z
    simpa only [Polynomial.count_roots] using hmult z
  rw [Polynomial.eq_prod_roots_of_monic_of_splits_id hP (IsAlgClosed.splits P),
    Polynomial.eq_prod_roots_of_monic_of_splits_id hQ (IsAlgClosed.splits Q), hroots]

theorem source_support_derivative_at (α : ι → ℂ) (i : ι) :
    (Source.support Finset.univ α).derivative.eval (α i) =
      (Source.support (Finset.univ.erase i) α).eval (α i) := by
  have hd := Source.derivative_sourcePolynomial Finset.univ α (fun _ => 1)
    (fun _ _ => Nat.zero_lt_one)
  simp only [Source.sourcePolynomial, pow_one, Source.inheritedFactor, Nat.sub_self,
    pow_zero, Finset.prod_const_one, mul_one, Nat.cast_one] at hd
  change (Source.support Finset.univ α).derivative =
    Source.rawNumerator Finset.univ α (fun _ => (1 : ℂ)) at hd
  rw [hd, Source.rawNumerator_eval_at_source Finset.univ α (fun _ => (1 : ℂ))
    (Finset.mem_univ i), one_mul]

/-- The residue quotient is an exact algebraic identity at each simple
source of the support polynomial. -/
theorem source_mass_residue_formula (α ν : ι → ℂ) (hα : Function.Injective α)
    (hn : Source.mass Finset.univ ν ≠ 0) (i : ι) :
    ν i = Source.mass Finset.univ ν *
      (Source.numerator Finset.univ α ν).eval (α i) /
        (Source.support Finset.univ α).derivative.eval (α i) := by
  rw [source_support_derivative_at]
  have hd : (Source.support (Finset.univ.erase i) α).eval (α i) ≠ 0 := by
    apply Source.support_eval_nonzero
    intro j hj hij
    exact (Finset.mem_erase.mp hj).1 (hα hij.symm)
  rw [Source.numerator_eval_at_source _ _ _ (Finset.mem_univ i)]
  rw [Source.support_eval] at hd ⊢
  field_simp

end PolynomialGeometry.PolynomialRecovery

end
end

/-! ## SchoenbergStarter.PolynomialDeficit -/

section

/-! Transfer between a polynomial derivative, with all roots counted, and its
grouped numerator for normalized positive root multiplicities. -/
noncomputable section
open scoped BigOperators
open Polynomial
open PolynomialGeometry

namespace SchoenbergStarter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relative multiplicity of one of the distinct roots. -/
def rootWeight (m : ι → ℕ) (i : ι) : ℝ := (m i : ℝ) / ((∑ j, m j : ℕ) : ℝ)

omit [DecidableEq ι] in
private theorem total_ne_zero [Nonempty ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    (∑ i, m i) ≠ 0 :=
  (Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty).ne'

omit [DecidableEq ι] in
theorem rootWeight_pos [Nonempty ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) (i : ι) :
    0 < rootWeight m i := by
  unfold rootWeight
  exact div_pos (by exact_mod_cast hm i)
    (by exact_mod_cast Nat.pos_of_ne_zero (total_ne_zero m hm))

omit [DecidableEq ι] in
theorem sum_rootWeight [Nonempty ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    ∑ i, rootWeight m i = 1 := by
  have hn : (((∑ i, m i) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast total_ne_zero m hm
  simpa only [rootWeight, ← Finset.sum_div, ← Nat.cast_sum] using div_self hn

private theorem normalized_numerator_eq [Nonempty ι]
    (α : ι → ℂ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ)) =
    Source.numerator Finset.univ α (fun i => (m i : ℂ)) := by
  have hweight : Source.mass Finset.univ (fun i => (rootWeight m i : ℂ)) = 1 := by
    unfold Source.mass
    rw [← Complex.ofReal_sum, sum_rootWeight m hm, Complex.ofReal_one]
  rw [Source.numerator, hweight, inv_one, C_1, one_mul, Source.numerator]
  unfold Source.rawNumerator Source.mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← C_mul]
  simp [rootWeight, div_eq_inv_mul, Nat.cast_sum]

omit [DecidableEq ι] in
private theorem sourceRoots (α : ι → ℂ) (k : ι → ℕ) :
    (Source.sourcePolynomial Finset.univ α k).roots =
      ∑ i, Multiset.replicate (k i) (α i) := by
  classical
  unfold Source.sourcePolynomial
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]
  rfl

/-- A scalar multiple has the same derivative roots, including all inherited copies. -/
theorem derivative_roots_split [Nonempty ι]
    (α : ι → ℂ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) (a : ℂ) (ha : a ≠ 0) :
    (C a * Source.sourcePolynomial Finset.univ α m).derivative.roots =
    (Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))).roots +
      ∑ i, Multiset.replicate (m i - 1) (α i) := by
  have hn : Source.mass Finset.univ (fun i => (m i : ℂ)) ≠ 0 := by
    simpa [Source.mass, ← Nat.cast_sum] using
      (Nat.cast_ne_zero.mpr (total_ne_zero m hm) : ((∑ i, m i : ℕ) : ℂ) ≠ 0)
  have hq := (Source.numerator_isMonicOfDegree Finset.univ α _ hn).monic.ne_zero
  have hI : Source.inheritedFactor Finset.univ α m ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [derivative_C_mul, roots_C_mul _ ha,
    Source.inherited_derivative_identity _ _ _ (fun i _ => hm i) hn,
    mul_assoc, roots_C_mul _ hn, roots_mul (mul_ne_zero hq hI),
    normalized_numerator_eq α m hm]
  exact congrArg (_ + ·) (sourceRoots α fun i => m i - 1)

omit [DecidableEq ι] in
private theorem source_eval_ne_zero_iff
    (α : ι → ℂ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    (C a * Source.sourcePolynomial Finset.univ α m).eval z ≠ 0 ↔
      ∀ i, z ≠ α i := by
  simp [Source.sourcePolynomial, eval_prod, ha, Finset.prod_ne_zero_iff,
    (hm _).ne', sub_ne_zero]

/-- Filtering the actual derivative roots by nonvanishing of the polynomial
gives exactly the genuine roots, with their multiplicities. -/
theorem genuine_derivative_roots_eq [Nonempty ι]
    (α : ι → ℂ) (hα : Function.Injective α) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (a : ℂ) (ha : a ≠ 0) :
    let p := C a * Source.sourcePolynomial Finset.univ α m
    p.derivative.roots.filter (fun z => p.eval z ≠ 0) =
    (Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))).roots := by
  classical
  dsimp only
  rw [derivative_roots_split α m hm a ha, Multiset.filter_add]
  have hg : Source.mass Finset.univ (fun i => (rootWeight m i : ℂ)) = 1 := by
    unfold Source.mass
    rw [← Complex.ofReal_sum, sum_rootWeight m hm, Complex.ofReal_one]
  apply Eq.trans (congrArg₂ (· + ·) (Multiset.filter_eq_self.mpr ?_) (Multiset.filter_eq_nil.mpr ?_))
  · simp
  · intro z hz
    rw [source_eval_ne_zero_iff α m hm a ha]
    intro i hzi
    subst z
    exact Source.numerator_ne_zero_at_source _ _ _ hα.injOn (by rw [hg]; exact one_ne_zero)
      (Finset.mem_univ i) (by exact_mod_cast (rootWeight_pos m hm i).ne') (isRoot_of_mem_roots hz)
  · intro z hz haway
    simp [Multiset.mem_sum, Multiset.mem_replicate] at hz
    obtain ⟨i, _, rfl⟩ := hz
    exact (source_eval_ne_zero_iff α m hm a ha _).mp haway i rfl

omit [DecidableEq ι] in
private theorem sum_map_replicates {M : Type*} [AddCommMonoid M]
    (α : ι → ℂ) (k : ι → ℕ) (f : ℂ → M) :
    ((∑ i, Multiset.replicate (k i) (α i)).map f).sum = ∑ i, k i • f (α i) := by
  let L := (Multiset.sumAddMonoidHom (M := M)).comp (Multiset.mapAddMonoidHom f)
  change L (∑ i, Multiset.replicate (k i) (α i)) = _
  rw [map_sum]
  simp [L, Multiset.sumAddMonoidHom, Multiset.map_replicate]

omit [DecidableEq ι] in
theorem source_degree (α : ι → ℂ) (m : ι → ℕ) (a : ℂ) (ha : a ≠ 0) :
    (C a * Source.sourcePolynomial Finset.univ α m).natDegree = ∑ i, m i := by
  rw [natDegree_C_mul ha]
  unfold Source.sourcePolynomial
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow]

omit [DecidableEq ι] in
theorem source_sum_roots {M : Type*} [AddCommMonoid M] (α : ι → ℂ) (m : ι → ℕ)
    (a : ℂ) (ha : a ≠ 0) (f : ℂ → M) :
    ((C a * Source.sourcePolynomial Finset.univ α m).roots.map f).sum =
      ∑ i, m i • f (α i) := by
  rw [roots_C_mul _ ha, sourceRoots]
  exact sum_map_replicates α m f

/-- Arithmetic mean of the polynomial roots, including multiplicity. -/
def rootCentroid (p : ℂ[X]) : ℂ := p.roots.sum / (p.natDegree : ℂ)

/-- Mean squared distance from the centroid, counting all root multiplicities. -/
def rootVariance (p : ℂ[X]) : ℝ :=
  (p.roots.map fun z => Complex.normSq (z - rootCentroid p)).sum / (p.natDegree : ℝ)

omit [DecidableEq ι] in
theorem source_centroid (α : ι → ℂ) (m : ι → ℕ) (a : ℂ) (ha : a ≠ 0) :
    rootCentroid (C a * Source.sourcePolynomial Finset.univ α m) =
      ∑ i, (rootWeight m i : ℂ) * α i := by
  unfold rootCentroid
  rw [source_degree α m a ha]
  have h := source_sum_roots α m a ha (id : ℂ → ℂ)
  rw [Multiset.map_id] at h
  simp only [id_eq, nsmul_eq_mul] at h
  rw [h, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rootWeight, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

omit [DecidableEq ι] in
theorem source_variance (α : ι → ℂ) (m : ι → ℕ) (a : ℂ) (ha : a ≠ 0) :
    let p := C a * Source.sourcePolynomial Finset.univ α m
    rootVariance p = ∑ i, rootWeight m i * Complex.normSq (α i - rootCentroid p) := by
  dsimp only
  unfold rootVariance
  rw [source_degree α m a ha, source_sum_roots α m a ha, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rootWeight, nsmul_eq_mul]
  ring

/-- The Frobenius expression for the distinct-source numerator agrees with
the original variance deficit, in which every root of the derivative is counted. -/
theorem polynomial_deficit_eq [Nonempty ι]
    (α : ι → ℂ) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (a : ℂ) (ha : a ≠ 0) (c : ℂ) :
    let p := C a * Source.sourcePolynomial Finset.univ α m
    let f := fun z => Complex.normSq (z - c)
    ((p.natDegree : ℝ) - 2) * (∑ i, rootWeight m i * f (α i)) -
        (p.derivative.roots.map f).sum =
      (∑ i, (1 - 2 * rootWeight m i) * f (α i)) -
        ((Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))).roots.map f).sum := by
  dsimp only
  rw [source_degree α m a ha, derivative_roots_split α m hm a ha, Multiset.map_add,
    Multiset.sum_add, sum_map_replicates]
  simp only [nsmul_eq_mul]
  have hn : ((∑ i, m i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast total_ne_zero m hm
  rw [Finset.mul_sum]
  suffices h : (∑ i, (((↑(∑ j, m j : ℕ) : ℝ) - 2) * (rootWeight m i * Complex.normSq (α i - c)) -
      ((m i - 1 : ℕ) : ℝ) * Complex.normSq (α i - c))) =
        ∑ i, (1 - 2 * rootWeight m i) * Complex.normSq (α i - c) by
    rw [Finset.sum_sub_distrib] at h
    linarith
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_sub (hm i), Nat.cast_one]
  unfold rootWeight
  field_simp [hn]
  ring

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.ActualPolynomial -/

section

/-! Enumerate the distinct roots of an input polynomial without supplying any of them as data. -/

noncomputable section

open Polynomial PolynomialGeometry
open scoped BigOperators

namespace SchoenbergStarter

/-- The degree counts the roots with multiplicity, also for a nonmonic complex polynomial. -/
theorem card_roots_complex (p : ℂ[X]) : p.roots.card = p.natDegree := by
  simpa using (Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm

/-- For every positive-degree input choose one coordinate for each distinct root. The coordinate
weights are the actual root counts. The extra scalar is its original leading coefficient. -/
theorem exists_root_enumeration (p : ℂ[X]) (hd : 0 < p.natDegree) :
    ∃ (d : ℕ) (e : Fin (d+1) ≃ ↥p.roots.toFinset),
      (∀ i, 0 < p.roots.count (e i : ℂ)) ∧
      (∑ i, p.roots.count (e i : ℂ)) = p.natDegree ∧
      p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ
        (fun i => (e i : ℂ)) (fun i => p.roots.count (e i : ℂ)) := by
  classical
  have hr : p.roots ≠ 0 := fun h => by simp [← card_roots_complex p, h] at hd
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hr
  have hc : 0 < p.roots.toFinset.card :=
    Finset.card_pos.mpr ⟨a, Multiset.mem_toFinset.mpr ha⟩
  obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let e : Fin (d+1) ≃ ↥p.roots.toFinset := (Finset.equivFinOfCardEq hd').symm
  refine ⟨d, e, fun i => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (e i).property), ?_, ?_⟩
  · calc
      (∑ i, p.roots.count (e i : ℂ)) = ∑ a : ↥p.roots.toFinset, p.roots.count (a : ℂ) :=
        e.sum_comp (fun a => p.roots.count (a : ℂ))
      _ = _ := by rw [Finset.sum_coe_sort p.roots.toFinset (fun a => p.roots.count a), Multiset.toFinset_sum_count_eq, card_roots_complex]
  · calc
      p = C p.leadingCoeff * (p.roots.map fun a => X - C a).prod :=
        eq_prod_roots_of_splits_id (IsAlgClosed.splits p)
      _ = C p.leadingCoeff * ∏ a : ↥p.roots.toFinset, (X - C (a : ℂ)) ^ p.roots.count (a : ℂ) := by
        rw [Finset.prod_coe_sort p.roots.toFinset (fun a => (X - C a) ^ p.roots.count a), Finset.prod_multiset_map_count]
      _ = _ := by
        congr 1
        exact (e.prod_comp (fun a => (X - C (a : ℂ)) ^ p.roots.count (a : ℂ))).symm

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.Basis -/

section

/-! Coordinate realization of the compression of a diagonal map to one orthogonal complement. -/

open scoped BigOperators Matrix InnerProductSpace

noncomputable section

namespace SchoenbergStarter

variable {d : ℕ}

abbrev sourcePerp (b : Fin (d+1) → ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin (d+1))) :=
  (ℂ ∙ (WithLp.toLp 2 b : EuclideanSpace ℂ (Fin (d+1))))ᗮ

theorem sourcePerp_finrank (b : Fin (d+1) → ℂ) (hb : ∑ i, star (b i) * b i = 1) :
    Module.finrank ℂ (sourcePerp b) = d := by
  have hv : (WithLp.toLp 2 b : EuclideanSpace ℂ (Fin (d+1))) ≠ 0 := by
    intro h
    have h0 : ∀ i, b i = 0 := fun i => congrArg (fun x : EuclideanSpace ℂ (Fin (d+1)) => x i) h
    simp [h0] at hb
  letI : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin (d+1))) = d+1) := ⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton hv

/-- Compress the diagonal operator by orthogonally projecting its output to the source complement. -/
noncomputable def compressionOp (b z : Fin (d+1) → ℂ) : Module.End ℂ (sourcePerp b) :=
  (sourcePerp b).orthogonalProjection.toLinearMap.comp <|
    (Matrix.toEuclideanLin (Matrix.diagonal z)).comp (sourcePerp b).subtype

/-- The columns are the original ambient coordinates of the chosen orthonormal basis. -/
def basisColumns {b : Fin (d+1) → ℂ} (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b)) :
    Matrix (Fin (d+1)) (Fin d) ℂ :=
  fun i j => ((v j : sourcePerp b) : EuclideanSpace ℂ (Fin (d+1))) i

theorem basisColumns_gram {b : Fin (d+1) → ℂ} (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b)) :
    (basisColumns v)ᴴ * basisColumns v = 1 := by
  classical
  ext i j
  have h := v.inner_eq_ite i j
  change inner ℂ ((v i).val) ((v j).val) = _ at h
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, basisColumns, mul_comm] using h

theorem basisColumns_orthogonal {b : Fin (d+1) → ℂ} (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b))
    (j : Fin d) : ∑ i, star (b i) * basisColumns v i j = 0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v j).property
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, basisColumns,
    mul_comm] using h

theorem compressionOp_toMatrix {b : Fin (d+1) → ℂ} (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b))
    (z : Fin (d+1) → ℂ) :
    LinearMap.toMatrix v.toBasis v.toBasis (compressionOp b z) =
      (basisColumns v)ᴴ * Matrix.diagonal z * basisColumns v := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply, v.coe_toBasis_repr_apply, v.repr_apply_apply]
  change inner ℂ (v i) ((sourcePerp b).orthogonalProjection
      (Matrix.toEuclideanLin (Matrix.diagonal z) (v j).val)) = _
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, basisColumns, Matrix.diagonal,
    Matrix.conjTranspose_apply, mul_comm, mul_left_comm, mul_assoc]

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.Flag -/

section

/-! # A Schur basis for the finite complex compression

Peel off one unit eigenvector, compress to its orthogonal complement, and
repeat. The diagonal of the resulting upper triangular matrix enumerates all
characteristic roots with their algebraic multiplicities. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate BigOperators
open Module Polynomial

namespace SchoenbergStarter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem schur_entry {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ V)
    (A : Module.End ℂ V) (i j : Fin n) :
    LinearMap.toMatrix b.toBasis b.toBasis A i j = inner ℂ (b i) (A (b j)) := by
  rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

/-- Orthogonal complement of the first vector in a Schur basis. -/
abbrev schurComplement (v : V) := (ℂ ∙ v)ᗮ

/-- Compression of the linear map after removing one basis vector. -/
abbrev schurComplementOp (A : Module.End ℂ V) (v : V) : Module.End ℂ (schurComplement v) :=
  (schurComplement v).orthogonalProjection.toLinearMap ∘ₗ A ∘ₗ (schurComplement v).subtype

/-- Prepending a chosen unit eigenvector to a Schur basis of the compression
produces a Schur basis of the full operator. -/
theorem prepend_schur_eigenvector {n : ℕ} (A : Module.End ℂ V) (hn : finrank ℂ V = n + 1)
    (w : ℂ) (v : V) (hv : ‖v‖ = 1) (hAv : A v = w • v)
    (a : OrthonormalBasis (Fin n) ℂ (schurComplement v))
    (ha : (LinearMap.toMatrix a.toBasis a.toBasis (schurComplementOp A v)).BlockTriangular id) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id ∧
      b 0 = v ∧ ∀ i, b i.succ = (a i : V) := by
  classical
  let f := Matrix.vecCons v (fun i : Fin n => (a i : V))
  have hf : Orthonormal ℂ f := by
    apply orthonormal_vecCons_iff.mpr
    exact ⟨hv, fun i => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (a i).property,
      a.orthonormal⟩
  have hspan := hf.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using hn.symm)
  let b := OrthonormalBasis.mk hf hspan.ge
  have hb : ⇑b = f := OrthonormalBasis.coe_mk _ _
  refine ⟨b, ?_, by rw [hb]; rfl, fun i => by rw [hb]; rfl⟩
  intro i j hij
  rw [schur_entry, hb]
  change j < i at hij
  induction i using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hij).elim
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      change inner ℂ (a i : V) (A v) = 0
      rw [hAv, inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (a i).property,
        mul_zero]
    | succ j =>
      have hh := ha (Fin.succ_lt_succ_iff.mp hij)
      rw [schur_entry] at hh
      exact (Submodule.inner_orthogonalProjection_eq_of_mem_left (a i) (A (a j : V))).symm.trans hh

omit [FiniteDimensional ℂ V] in
/-- Normalize a given eigenvector while retaining its line. -/
theorem normalized_schur_eigenvector (A : Module.End ℂ V) (w : ℂ) (x : V) (hx : x ≠ 0)
    (hAx : A x = w • x) :
    ∃ v : V, ‖v‖ = 1 ∧ A v = w • v ∧ x ∈ ℂ ∙ v := by
  let k : ℂ := (‖x‖⁻¹ : ℂ)
  have hk : k ≠ 0 := by simp [k, hx]
  refine ⟨k • x, norm_smul_inv_norm hx, ?_, ?_⟩
  · rw [map_smul, hAx, smul_comm]
  · rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hk) x]
    exact Submodule.mem_span_singleton_self x

/-- Any finite-dimensional complex endomorphism has an orthonormal upper triangular basis. -/
theorem exists_schur_basis {n : ℕ} (A : Module.End ℂ V) (hn : finrank ℂ V = n) :
    ∃ b : OrthonormalBasis (Fin n) ℂ V, (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id := by
  classical
  induction n generalizing V with
  | zero =>
    exact ⟨(stdOrthonormalBasis ℂ V).reindex (finCongr hn), fun i => i.elim0⟩
  | succ n ih =>
    letI : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨z, hz⟩ := A.exists_eigenvalue
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    obtain ⟨v, hv, hAv, _⟩ := normalized_schur_eigenvector A z x hx.2 hx.apply_eq_smul
    letI : Fact (finrank ℂ V = n + 1) := ⟨hn⟩
    have hU : finrank ℂ (schurComplement v) = n :=
      Submodule.finrank_orthogonal_span_singleton (fun h => by simp [h] at hv)
    obtain ⟨a, ha⟩ := ih (schurComplementOp A v) hU
    obtain ⟨b, hb, _, _⟩ := prepend_schur_eigenvector A hn z v hv hAv a ha
    exact ⟨b, hb⟩

/-- The diagonal of an upper triangular matrix enumerates its characteristic
roots, including all algebraic multiplicities. -/
theorem triangular_roots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.BlockTriangular id) :
    M.charpoly.roots = Finset.univ.val.map (fun j => M j j) := by
  rw [Matrix.charpoly_of_upperTriangular _ hM]
  unfold Finset.prod
  simpa only [Multiset.map_map, Function.comp_def] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun j => M j j))

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.SourceSchur -/

section

/-! An orthonormal Schur basis of a source complement in the original ambient coordinates. -/

noncomputable section

open scoped Matrix BigOperators

namespace SchoenbergStarter

/-- Apply Schur's theorem to a submodule with its induced scalar and inner product structures. -/
private theorem subspace_schur {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ E) (A : Module.End ℂ S) {d : ℕ}
    (hd : Module.finrank ℂ S = d) :
    ∃ v : OrthonormalBasis (Fin d) ℂ S,
      (LinearMap.toMatrix v.toBasis v.toBasis A).BlockTriangular id :=
  exists_schur_basis A hd

/-- Choose the source complement columns so that the diagonal compression is upper triangular. -/
theorem schur_source_columns {d : ℕ} (b α : Fin (d+1) → ℂ) (hb : ∑ i, star (b i)*b i = 1) :
    ∃ Q : Matrix (Fin (d+1)) (Fin d) ℂ, Qᴴ * Q = 1 ∧
      (∀ j, ∑ i, star (b i)*Q i j = 0) ∧ (Qᴴ * Matrix.diagonal α * Q).BlockTriangular id := by
  obtain ⟨v, hv⟩ := subspace_schur (E := EuclideanSpace ℂ (Fin (d+1))) (sourcePerp b)
      (compressionOp b α) (sourcePerp_finrank b hb)
  refine ⟨basisColumns v, basisColumns_gram v, basisColumns_orthogonal v, ?_⟩
  rwa [← compressionOp_toMatrix v α]

end SchoenbergStarter

end
end

/-! ## PolynomialGeometry.Compression -/

section

/-!
# Strict localization of genuine weighted critical points

This file proves the strict disk localization used in Theorems 2.1 and 4.1
directly from the positive source partial-fraction equation. It does not
assume a matrix compression or its spectral conclusion.
-/

namespace PolynomialGeometry.Compression

open scoped BigOperators
open Complex

/-- Outside the source disk, every logarithmic-derivative summand has a
strictly positive radial component. The denominator must be nonzero. -/
theorem radial_div_re_pos (w a : ℂ) (hne : w ≠ a)
    (hsize : Complex.normSq a ≤ Complex.normSq w) :
    0 < (w / (w - a)).re := by
  have hd : 0 < Complex.normSq (w - a) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hn : 0 < w.re * (w.re - a.re) + w.im * (w.im - a.im) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hd hsize
    nlinarith
  rw [Complex.div_re, Complex.sub_re, Complex.sub_im, ← add_div]
  exact div_pos hn hd

/-- A zero of a positive weighted source sum, distinct from every source
in the closed unit disk, lies strictly in the open disk. Nonempty sources
are enough; no separation of source positions is required for this lemma. -/
theorem source_zero_norm_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    (α : ι → ℂ) (ν : ι → ℝ) (w : ℂ)
    (hν : ∀ j, 0 < ν j) (hα : ∀ j, ‖α j‖ ≤ 1)
    (hsep : ∀ j, w ≠ α j)
    (hzero : (∑ j, (ν j : ℂ) / (w - α j)) = 0) :
    ‖w‖ < 1 := by
  classical
  by_contra h
  have hw : 1 ≤ ‖w‖ := le_of_not_gt h
  have hsize : ∀ j, Complex.normSq (α j) ≤ Complex.normSq w := by
    intro j
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have hj := hα j
    have hnonneg := norm_nonneg (α j)
    nlinarith
  have hpos : ∀ j, 0 < ν j * (w / (w - α j)).re := by
    intro j
    exact mul_pos (hν j) (radial_div_re_pos w (α j) (hsep j) (hsize j))
  have hsumpos : 0 < ∑ j, ν j * (w / (w - α j)).re := by
    exact Finset.sum_pos (fun j _ => hpos j) Finset.univ_nonempty
  have heq : (∑ j, (ν j : ℂ) * (w / (w - α j))) = 0 := by
    calc
      _ = w * ∑ j, (ν j : ℂ) / (w - α j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = 0 := by rw [hzero, mul_zero]
  have hre := congrArg Complex.re heq
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hre
  linarith

end PolynomialGeometry.Compression

end

/-! ## PolynomialGeometry.CompressionDet -/

section

/-!
# Determinant formula for a diagonal-source compression

The algebraic part of Theorem 2.1 is proved for a supplied unitary
coordinate matrix. Its first column is the normalized source direction;
the other columns give the compression basis. No characteristic-polynomial
identity is assumed.
-/

open scoped BigOperators Matrix ENNReal NNReal
open Matrix Polynomial

namespace PolynomialGeometry.CompressionDet

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

theorem adjugate_conjugation (A U V : Matrix ι ι R)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    (V * A * U).adjugate = V * A.adjugate * U := by
  have hU : U.adjugate = U.det • V := by
    calc
      U.adjugate = U.adjugate * (U * V) := by rw [hUV, Matrix.mul_one]
      _ = (U.adjugate * U) * V := by rw [Matrix.mul_assoc]
      _ = U.det • V := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hV : V.adjugate = V.det • U := by
    calc
      V.adjugate = V.adjugate * (V * U) := by rw [hVU, Matrix.mul_one]
      _ = (V.adjugate * V) * U := by rw [Matrix.mul_assoc]
      _ = V.det • U := by rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hd : U.det * V.det = 1 := by
    rw [← Matrix.det_mul, hUV, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hU, hV]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm V.det U.det, hd, one_smul, ← Matrix.mul_assoc]

theorem cofactor_zero_eq_charpoly (d : ℕ) (A : Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    A.charmatrix.adjugate 0 0 = (A.submatrix Fin.succ Fin.succ).charpoly := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  congr 1
  ext i j : 1
  by_cases hij : i = j
  · subst j
    simp [Fin.succAbove_zero]
  · simp [Fin.succAbove_zero, hij]

theorem charmatrix_conjugation (A U V : Matrix ι ι R)
    (hVU : V * U = 1) :
    (V * A * U).charmatrix =
      V.map C * A.charmatrix * U.map C := by
  have hmap : V.map C * U.map C = (1 : Matrix ι ι R[X]) := by
    rw [← Matrix.map_mul]
    simp [hVU]
  simp only [Matrix.charmatrix, RingHom.mapMatrix_apply, Matrix.map_mul,
    Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hmap]

/-- The compressed characteristic polynomial is the cofactor selected by
the distinguished source column. This identity holds over any commutative
ring and does not require distinct source positions. -/
theorem charpoly_compression_diagonal (d : ℕ)
    (α : Fin (d + 1) → R)
    (U V : Matrix (Fin (d + 1)) (Fin (d + 1)) R)
    (hUV : U * V = 1) (hVU : V * U = 1) :
    ((V * diagonal α * U).submatrix Fin.succ Fin.succ).charpoly =
      ∑ j, C (V 0 j * U j 0) *
        ∏ k ∈ Finset.univ.erase j, (X - C (α k)) := by
  have hUVc : U.map C * V.map C = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R[X]) := by
    rw [← Matrix.map_mul]
    simp [hUV]
  have hVUc : V.map C * U.map C = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) R[X]) := by
    rw [← Matrix.map_mul]
    simp [hVU]
  rw [← cofactor_zero_eq_charpoly, charmatrix_conjugation _ _ _ hVU,
    adjugate_conjugation _ _ _ hUVc hVUc,
    Matrix.charmatrix_diagonal, Matrix.adjugate_diagonal, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_mul]
  ring

/-- Put the normalized source direction first and the compression columns after it. -/
def sourceCoordinates (d : ℕ) (b : Fin (d + 1) → ℂ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun i j => Fin.cases (b i) (fun k => Q i k) j

@[simp] theorem sourceCoordinates_zero (d : ℕ) (b : Fin (d + 1) → ℂ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ) (i : Fin (d + 1)) :
    sourceCoordinates d b Q i 0 = b i := rfl

@[simp] theorem sourceCoordinates_succ (d : ℕ) (b : Fin (d + 1) → ℂ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ) (i : Fin (d + 1)) (j : Fin d) :
    sourceCoordinates d b Q i j.succ = Q i j := rfl

/-- A normalized column and orthonormal orthogonal complement form unitary coordinates. -/
theorem sourceCoordinates_unitary (d : ℕ) (b : Fin (d + 1) → ℂ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1)
    (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) :
    (sourceCoordinates d b Q)ᴴ * sourceCoordinates d b Q = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hb
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hbQ j
  · refine Fin.cases ?_ (fun j => ?_) j
    · have h := congrArg star (hbQ i)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum, mul_comm] using h
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
        congrFun (congrFun hQ i) j

/-- Deleting the source coordinate gives the usual matrix compression. -/
theorem sourceCoordinates_minor (d : ℕ) (α b : Fin (d + 1) → ℂ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ) :
    (((sourceCoordinates d b Q)ᴴ * diagonal α * sourceCoordinates d b Q).submatrix Fin.succ Fin.succ) = Qᴴ * diagonal α * Q := by
  ext i j
  simp [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply ]

/-- Weighted derivative compression in the source weights `conj bⱼ * bⱼ`.
Only normalization and orthogonality are hypotheses. The polynomial identity
is the conclusion, including at the source positions. -/
theorem weighted_compression_charpoly (d : ℕ) (α b : Fin (d + 1) → ℂ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1)
    (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) :
    (Qᴴ * diagonal α * Q).charpoly =
      ∑ j, C (star (b j) * b j) *
        ∏ k ∈ Finset.univ.erase j, (X - C (α k)) := by
  have hVU := sourceCoordinates_unitary d b Q hb hQ hbQ
  have hUV := Matrix.mul_eq_one_comm.mp hVU
  have h := charpoly_compression_diagonal d α (sourceCoordinates d b Q)
    (sourceCoordinates d b Q)ᴴ hUV hVU
  rw [sourceCoordinates_minor] at h
  simpa only [Matrix.conjTranspose_apply, sourceCoordinates_zero] using h

/-- The concrete source direction used in the paper. -/
noncomputable def normalizedSource (d : ℕ) (ν : Fin (d + 1) → ℝ) :
    Fin (d + 1) → ℂ :=
  fun j => ((Real.sqrt (ν j) / Real.sqrt (∑ k, ν k) : ℝ) : ℂ)

theorem totalMass_pos (d : ℕ) (ν : Fin (d + 1) → ℝ)
    (hν : ∀ j, 0 < ν j) : 0 < ∑ j, ν j :=
  Finset.sum_pos (fun j _ => hν j) Finset.univ_nonempty

theorem normalizedSource_weight (d : ℕ) (ν : Fin (d + 1) → ℝ)
    (hν : ∀ j, 0 < ν j) (j : Fin (d + 1)) :
    star (normalizedSource d ν j) * normalizedSource d ν j =
      (ν j : ℂ) / ((∑ k, ν k : ℝ) : ℂ) := by
  have hr : (Real.sqrt (ν j) / Real.sqrt (∑ k, ν k)) *
      (Real.sqrt (ν j) / Real.sqrt (∑ k, ν k)) = ν j / ∑ k, ν k := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (hν j).le,
      Real.mul_self_sqrt (totalMass_pos d ν hν).le]
  simpa only [normalizedSource, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div] using congrArg Complex.ofReal hr

theorem normalizedSource_normalized (d : ℕ) (ν : Fin (d + 1) → ℝ)
    (hν : ∀ j, 0 < ν j) :
    ∑ j, star (normalizedSource d ν j) * normalizedSource d ν j = 1 := by
  simp only [normalizedSource_weight d ν hν]
  rw [← Finset.sum_div, ← Complex.ofReal_sum, div_self]
  exact_mod_cast ne_of_gt (totalMass_pos d ν hν)

/-- The determinant part of weighted derivative compression, with exactly
the positive real masses and square-root source column of the article. -/
theorem positive_weight_compression_charpoly (d : ℕ) (α : Fin (d + 1) → ℂ)
    (ν : Fin (d + 1) → ℝ) (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hν : ∀ j, 0 < ν j) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (normalizedSource d ν i) * Q i j = 0) :
    (Qᴴ * diagonal α * Q).charpoly =
      Source.numerator Finset.univ α (fun j => (ν j : ℂ)) := by
  rw [weighted_compression_charpoly d α (normalizedSource d ν) Q
    (normalizedSource_normalized d ν hν) hQ hbQ]
  simp only [normalizedSource_weight d ν hν]
  simp only [Source.numerator, Source.rawNumerator, Source.support, Source.mass]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [div_eq_mul_inv, map_mul]
  simp only [Complex.ofReal_sum]
  ring

/-- Every root of the grouped compression polynomial lies strictly inside
the disk. Distinctness is used to rule out an inherited source root. -/
theorem positive_weight_compression_root_norm_lt_one (d : ℕ)
    (α : Fin (d + 1) → ℂ) (ν : Fin (d + 1) → ℝ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hν : ∀ j, 0 < ν j) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (normalizedSource d ν i) * Q i j = 0)
    (hα : Function.Injective α) (hdisk : ∀ j, ‖α j‖ ≤ 1)
    (w : ℂ) (hw : (Qᴴ * diagonal α * Q).charpoly.IsRoot w) : ‖w‖ < 1 := by
  have hn : Source.mass Finset.univ (fun j => (ν j : ℂ)) ≠ 0 := by
    simp only [Source.mass, ← Complex.ofReal_sum]
    exact_mod_cast ne_of_gt (totalMass_pos d ν hν)
  have hzero : (Source.numerator Finset.univ α (fun j => (ν j : ℂ))).eval w = 0 := by
    simpa only [positive_weight_compression_charpoly d α ν Q hν hQ hbQ] using hw
  have hsep : ∀ j, w ≠ α j := by
    intro j h
    have hj := Source.numerator_ne_zero_at_source Finset.univ α (fun j => (ν j : ℂ))
      (fun _ _ _ _ hij => hα hij) hn (Finset.mem_univ j)
      (by change (ν j : ℂ) ≠ 0; exact_mod_cast ne_of_gt (hν j))
    exact hj (h ▸ hzero)
  have hf := Source.sourceFunction_eq_normalized_numerator Finset.univ α
    (fun j => (ν j : ℂ)) w hn (fun j _ => hsep j)
  rw [hzero, mul_zero, zero_div] at hf
  exact Compression.source_zero_norm_lt_one α ν w hν hdisk hsep hf

/-- Finite matrices have a finite spectrum, so strict root bounds give a
strict spectral-radius bound without an extra uniform-margin hypothesis. -/
theorem spectralRadius_lt_one_of_charpoly_roots {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hroot : ∀ w, A.charpoly.IsRoot w → ‖w‖ < 1) :
    spectralRadius ℂ A < 1 := by
  have hfin : (spectrum ℂ A).Finite := by
    simpa only [← Matrix.mem_spectrum_iff_isRoot_charpoly] using
      Polynomial.finite_setOf_isRoot A.charpoly_monic.ne_zero
  rcases Set.eq_empty_or_nonempty (spectrum ℂ A) with hempty | hne
  · simp [spectralRadius, hempty]
  · obtain ⟨w, hw, heq⟩ := hfin.ciSup_mem_image
      (f := fun z : ℂ => (‖z‖₊ : ℝ≥0∞))
      (by obtain ⟨z, hz⟩ := hne; exact ⟨z, hz, by simp⟩)
    change (‖w‖₊ : ℝ≥0∞) = spectralRadius ℂ A at heq
    rw [← heq]
    exact_mod_cast hroot w (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hw)

/-- The strict spectral-radius conclusion of weighted derivative compression. -/
theorem positive_weight_compression_spectralRadius_lt_one (d : ℕ)
    (α : Fin (d + 1) → ℂ) (ν : Fin (d + 1) → ℝ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hν : ∀ j, 0 < ν j) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (normalizedSource d ν i) * Q i j = 0)
    (hα : Function.Injective α) (hdisk : ∀ j, ‖α j‖ ≤ 1) :
    spectralRadius ℂ (Qᴴ * diagonal α * Q) < 1 := by
  apply spectralRadius_lt_one_of_charpoly_roots
  exact positive_weight_compression_root_norm_lt_one d α ν Q hν hQ hbQ hα hdisk

end PolynomialGeometry.CompressionDet

end

/-! ## SchoenbergStarter.Frobenius -/

section

/-! The energy of a centered diagonal operator after removing its weighted
source direction.  We compute the full energy in unitary coordinates, then
remove precisely its first column and first row. -/

open scoped BigOperators Matrix
open Matrix PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

private theorem col_energy {m n : Type*} [Fintype m] (M : Matrix m n ℂ) (j : n) :
    ((∑ i, Complex.normSq (M i j) : ℝ) : ℂ) = (Mᴴ * M) j j := by
  simp only [Complex.ofReal_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.normSq_eq_conj_mul_self]

private theorem row_energy {m n : Type*} [Fintype n] (M : Matrix m n ℂ) (i : m) :
    ((∑ j, Complex.normSq (M i j) : ℝ) : ℂ) = (M * Mᴴ) i i := by
  simp only [Complex.ofReal_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj]

private theorem energy_trace {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    ((∑ j, ∑ i, Complex.normSq (M i j) : ℝ) : ℂ) = (Mᴴ * M).trace := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun j _ => col_energy M j)

private theorem conjugate_product {n : Type*} [Fintype n] [DecidableEq n]
    (U A B : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    (Uᴴ * A * U) * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
  calc
    _ = (Uᴴ * A) * (U * Uᴴ) * (B * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hU, Matrix.mul_one, Matrix.mul_assoc]

private theorem split_first_cross (d : ℕ) (f : Fin (d+1) → Fin (d+1) → ℝ)
    (h : f 0 0 = 0) :
    ∑ j, ∑ i, f i j =
       (∑ i, f i 0) + (∑ j, f 0 j) + ∑ j : Fin d, ∑ i : Fin d, f i.succ j.succ := by
  rw [Fin.sum_univ_succ (fun j => ∑ i, f i j), Fin.sum_univ_succ (f 0)]
  simp only [h, zero_add]
  rw [show (∑ j : Fin d, ∑ i, f i j.succ) =
      (∑ j : Fin d, f 0 j.succ) + ∑ j : Fin d, ∑ i : Fin d, f i.succ j.succ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => Fin.sum_univ_succ _)]
  ring

/-- In orthonormal coordinates for the complement of the unit source
column, the centered compression loses two weighted copies of the source
variance from the squared Frobenius norm.  The variables z are the source
positions after subtracting the weighted centroid. -/
theorem compression_frobenius (d : ℕ) (z b : Fin (d+1) → ℂ)
    (t : Fin (d+1) → ℝ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (ht : ∀ i, star (b i) * b i = (t i : ℂ))
    (hc : ∑ i, (t i : ℂ) * z i = 0) :
    (∑ j, ∑ i, Complex.normSq ((Qᴴ * diagonal z * Q) i j)) =
      ∑ i, (1 - 2 * t i) * Complex.normSq (z i) := by
  let U := sourceCoordinates d b Q
  let M := Uᴴ * diagonal z * U
  let v : Fin (d+1) → ℂ := fun i => (Complex.normSq (z i) : ℂ)
  have hU : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp (sourceCoordinates_unitary d b Q hb hQ hbQ)
  have hMstar : Mᴴ = Uᴴ * (diagonal z)ᴴ * U := by simp [M, Matrix.mul_assoc]
  have hDcol : (diagonal z)ᴴ * diagonal z = diagonal v := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Complex.normSq_eq_conj_mul_self.symm
  have hDrow : diagonal z * (diagonal z)ᴴ = diagonal v := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Complex.mul_conj _
  have hMc : Mᴴ * M = Uᴴ * diagonal v * U := by
    rw [hMstar, show M = Uᴴ * diagonal z * U from rfl, conjugate_product _ _ _ hU, hDcol]
  have hMr : M * Mᴴ = Uᴴ * diagonal v * U := by
    rw [hMstar, show M = Uᴴ * diagonal z * U from rfl, conjugate_product _ _ _ hU, hDrow]
  have hcoeff (a : Fin (d+1) → ℂ) :
      (Uᴴ * diagonal a * U) 0 0 = ∑ i, (t i : ℂ) * a i := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    change star (b i) * a i * b i = (t i : ℂ) * a i
    rw [← ht]
    ring
  have h0 : M 0 0 = 0 := (hcoeff z).trans hc
  have hfull : (∑ j, ∑ i, Complex.normSq (M i j)) = ∑ i, Complex.normSq (z i) := by
    apply Complex.ofReal_inj.mp
    rw [energy_trace, hMc, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal, Complex.ofReal_sum]
  have hnorm0 : (Uᴴ * diagonal v * U) 0 0 =
      ((∑ i, t i * Complex.normSq (z i) : ℝ) : ℂ) := by
    rw [hcoeff]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, v]
  have hcol : (∑ i, Complex.normSq (M i 0)) = ∑ i, t i * Complex.normSq (z i) := by
    apply Complex.ofReal_inj.mp
    rw [col_energy, hMc, hnorm0]
  have hrow : (∑ j, Complex.normSq (M 0 j)) = ∑ i, t i * Complex.normSq (z i) := by
    apply Complex.ofReal_inj.mp
    rw [row_energy, hMr, hnorm0]
  have hsplit := split_first_cross d (fun i j => Complex.normSq (M i j)) (by simp [h0])
  have hminor (i j : Fin d) : M i.succ j.succ = (Qᴴ * diagonal z * Q) i j :=
    congrFun (congrFun (sourceCoordinates_minor d z b Q) i) j
  simp only [hminor, hfull, hcol, hrow] at hsplit
  have hadd : (∑ i, (1-2*t i)*Complex.normSq (z i)) =
      (∑ i, Complex.normSq (z i)) - 2 * ∑ i, t i * Complex.normSq (z i) := by
    simp only [sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  linarith

/-- Removing the centroid commutes with compression to orthonormal columns. -/
theorem compression_sub_center {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : m → ℂ) (c : ℂ) (Q : Matrix m n ℂ)
    (hQ : Qᴴ * Q = 1) :
    Qᴴ * diagonal (fun i => a i - c) * Q =
      Qᴴ * diagonal a * Q - diagonal (fun _ => c) := by
  rw [← diagonal_sub, ← smul_one_eq_diagonal, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ, smul_one_eq_diagonal]

/-- Frobenius energy with the centroid and source vector determined directly
by the input positions and arbitrary positive masses. -/
theorem positive_weight_compression_frobenius (d : ℕ) (a : Fin (d+1) → ℂ)
    (ν : Fin (d+1) → ℝ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hν : ∀ i, 0 < ν i) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (normalizedSource d ν i) * Q i j = 0) :
    let t := fun i => ν i / ∑ k, ν k
    let c := ∑ i, (t i : ℂ) * a i
    (∑ j, ∑ i, Complex.normSq ((Qᴴ * diagonal a * Q - diagonal (fun _ => c) : Matrix (Fin d) (Fin d) ℂ) i j)) =
      ∑ i, (1 - 2 * t i) * Complex.normSq (a i - c) := by
  intro t c
  rw [← compression_sub_center _ _ Q hQ]
  apply compression_frobenius d _ (normalizedSource d ν) t Q
    (normalizedSource_normalized d ν hν) hQ hbQ
  · intro i
    simpa only [t, Complex.ofReal_div] using normalizedSource_weight d ν hν i
  · have ht : ∑ i, t i = 1 := by
      dsimp [t]
      rw [← Finset.sum_div, div_self (ne_of_gt (totalMass_pos d ν hν))]
    have ht' : ∑ i, (t i : ℂ) = 1 := by exact_mod_cast ht
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht', one_mul]
    exact sub_self c


end SchoenbergStarter

end

/-! ## SchoenbergStarter.Nearest -/

section

open scoped BigOperators

namespace Schoenberg

variable {ι : Type*} [Fintype ι]

/-- The sum of the `k` smallest entries, counted by their indices even when values tie.
If `k` exceeds the length, take all entries. -/
noncomputable def nearestSum (k : ℕ) (d : ι → ℝ) : ℝ := by
  classical
  let choices := (Finset.univ : Finset ι).powersetCard k
  exact if h : choices.Nonempty then choices.inf' h (fun s => ∑ i ∈ s, d i)
    else ∑ i, d i

/-- In its admissible range the minimum is attained by a set of exactly `k` indices. -/
theorem nearestSum_spec (k : ℕ) (d : ι → ℝ) (hk : k ≤ Fintype.card ι) :
    ∃ s : Finset ι, s.card = k ∧ nearestSum k d = ∑ i ∈ s, d i ∧
      ∀ u : Finset ι, u.card = k → nearestSum k d ≤ ∑ i ∈ u, d i := by
  classical
  let choices := (Finset.univ : Finset ι).powersetCard k
  have h : choices.Nonempty := Finset.powersetCard_nonempty.mpr (by simpa using hk)
  obtain ⟨s, hs, he⟩ := choices.exists_mem_eq_inf' h (fun u => ∑ i ∈ u, d i)
  have hdef : nearestSum k d = choices.inf' h (fun u => ∑ i ∈ u, d i) := by
    unfold nearestSum
    exact dif_pos h
  refine ⟨s, (Finset.mem_powersetCard.mp hs).2, hdef.trans he, ?_⟩
  intro u hu
  rw [hdef]
  exact Finset.inf'_le _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu⟩)

/-- The certificate of the nearest-distance estimate: fractional weights in the unit
interval of total mass `k` cannot undercut the sum of the `k` smallest entries. -/
theorem nearestSum_le_weighted (k : ℕ) (d q : ι → ℝ) (hk : k ≤ Fintype.card ι)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hs : ∑ i, q i = (k : ℝ)) :
    nearestSum k d ≤ ∑ i, q i * d i := by
  classical
  obtain ⟨s, hcard, he, hmin⟩ := nearestSum_spec k d hk
  rw [he]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have hk0 : k = 0 := by simpa using hcard.symm
    have hqsum : ∑ i, q i = 0 := by simpa [hk0] using hs
    have hqz : ∀ i, q i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hq0 i)).mp hqsum i (Finset.mem_univ i)
    simp [hqz]
  obtain ⟨a, ha, hamax⟩ := s.exists_max_image d hne
  have hcut (j : ι) (hj : j ∉ s) : d a ≤ d j := by
    have hj' : j ∉ s.erase a := fun h => hj (Finset.mem_of_mem_erase h)
    have hswap : (insert j (s.erase a)).card = k := by
      rw [Finset.card_insert_of_notMem hj', Finset.card_erase_add_one ha, hcard]
    have hm := hmin (insert j (s.erase a)) hswap
    rw [he, Finset.sum_insert hj'] at hm
    have he' := Finset.sum_erase_add s d ha
    linarith
  have hpt (i : ι) :
      (if i ∈ s then d i - d a else 0) ≤ q i * (d i - d a) := by
    by_cases hi : i ∈ s
    · simp only [if_pos hi]
      exact le_trans (le_of_eq (one_mul _).symm)
        (mul_le_mul_of_nonpos_right (hq1 i) (sub_nonpos.mpr (hamax i hi)))
    · simp only [if_neg hi]
      exact mul_nonneg (hq0 i) (sub_nonneg.mpr (hcut i hi))
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
  have hleft : (∑ i, if i ∈ s then d i - d a else 0) = (∑ i ∈ s, d i) - (k : ℝ) * d a := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_sub_distrib, hcard]
  have hright : (∑ i, q i * (d i - d a)) = (∑ i, q i * d i) - (k : ℝ) * d a := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs]
  rw [hleft, hright] at htotal
  linarith

@[simp] theorem nearestSum_zero (d : ι → ℝ) : nearestSum 0 d = 0 := by
  obtain ⟨s, hc, he, _⟩ := nearestSum_spec 0 d (Nat.zero_le _)
  simpa [Finset.card_eq_zero.mp hc] using he

/-- Projection weights often supply the cardinality bound automatically. -/
theorem nearestSum_le_weighted_of_mass (k : ℕ) (d q : ι → ℝ)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hs : ∑ i, q i = (k : ℝ)) :
    nearestSum k d ≤ ∑ i, q i * d i := by
  have hbound : (k : ℝ) ≤ (Fintype.card ι : ℝ) := by
    simpa [hs] using
      (Finset.sum_le_sum (s := Finset.univ) (f := q) (g := fun _ => (1 : ℝ))
        (fun i _ => hq1 i))
  exact nearestSum_le_weighted k d q (by exact_mod_cast hbound) hq0 hq1 hs

private theorem nearestSum_le_reindexed {κ : Type*} [Fintype κ]
    (e : ι ≃ κ) (k : ℕ) (d : κ → ℝ) (hk : k ≤ Fintype.card ι) :
    nearestSum k d ≤ nearestSum k (fun i => d (e i)) := by
  classical
  obtain ⟨s, hc, he, _⟩ := nearestSum_spec k (fun i => d (e i)) hk
  obtain ⟨_, _, _, hmin⟩ := nearestSum_spec k d (hk.trans_eq (Fintype.card_congr e))
  rw [he]
  simpa using hmin (s.map e.toEmbedding) (by simpa using hc)

/-- Reordering the distinct source positions leaves every partial nearest sum unchanged. -/
theorem nearestSum_equiv {κ : Type*} [Fintype κ]
    (e : ι ≃ κ) (k : ℕ) (d : κ → ℝ) :
    nearestSum k (fun i => d (e i)) = nearestSum k d := by
  classical
  by_cases hk : k ≤ Fintype.card ι
  · refine le_antisymm ?_ (nearestSum_le_reindexed e k d hk)
    simpa using nearestSum_le_reindexed e.symm k (fun i => d (e i))
      (hk.trans_eq (Fintype.card_congr e))
  · have hk' : ¬ k ≤ Fintype.card κ := by simpa [← Fintype.card_congr e] using hk
    simpa [nearestSum, hk, hk'] using e.sum_comp d

end Schoenberg

end

/-! ## SchoenbergStarter.Column -/

section

/-! The contribution of a set of orthonormal columns, after subtracting one
rank-one term. No assumption on the matrix's eigenvalues is used here. -/
open scoped BigOperators Matrix ComplexConjugate
open Matrix Complex

namespace SchoenbergStarter

variable {ι J : Type*} [Fintype ι] [Fintype J]

private def energy {τ : Type*} [Fintype τ] (x : τ → ℂ) : ℝ := ∑ i, normSq (x i)
private noncomputable def coefficient (x u : J → ℂ) : ℂ := ∑ j, x j * conj (u j)

private lemma cast_energy {τ : Type*} [Fintype τ] (x : τ → ℂ) :
    (energy x : ℂ) = star x ⬝ᵥ x := by
  simp [energy, dotProduct, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

/-- An isometry of columns preserves the sum of squared coordinate moduli. -/
theorem column_isometry_normSq [DecidableEq J] (Q : Matrix ι J ℂ)
    (hQ : Qᴴ * Q = 1) (v : J → ℂ) :
    (∑ i, normSq ((Q *ᵥ v) i)) = ∑ j, normSq (v j) := by
  change energy _ = energy _
  apply Complex.ofReal_injective
  rw [cast_energy, cast_energy, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]

omit [Fintype J] in
private lemma column_norm [DecidableEq J] (Q : Matrix ι J ℂ)
    (hQ : Qᴴ * Q = 1) (j : J) : ∑ i, normSq (Q i j) = 1 := by
  have hd := congrArg (fun M : Matrix J J ℂ => M j j) hQ
  apply Complex.ofReal_injective
  simpa [Matrix.mul_apply, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self] using hd

/-- Express a possibly zero row as a scalar multiple of a unit row. -/
private lemma unit_direction [Nonempty J] (h : J → ℂ) :
    ∃ u : J → ℂ, ∃ k : ℂ, energy u = 1 ∧ ∀ j, h j = k * u j := by
  classical
  by_cases hz : h = 0
  · let j₀ : J := Classical.choice ‹Nonempty J›
    refine ⟨fun j => if j = j₀ then 1 else 0, 0, ?_, ?_⟩
    · simp [energy, apply_ite]
    · simp [hz]
  · have he : 0 < energy h := by
      obtain ⟨j, hj⟩ : ∃ j, h j ≠ 0 := by
        by_contra! hh
        exact hz (funext hh)
      exact Finset.sum_pos' (fun i _ => normSq_nonneg _) ⟨j, Finset.mem_univ _, normSq_pos.mpr hj⟩
    let s := Real.sqrt (energy h)
    have hs : 0 < s := Real.sqrt_pos.2 he
    have hss : s * s = energy h := by simpa [s, sq] using Real.sq_sqrt he.le
    refine ⟨fun j => h j / (s : ℂ), (s : ℂ), ?_, ?_⟩
    · change ∑ j, normSq (h j / (s : ℂ)) = 1
      simp_rw [map_div₀, Complex.normSq_ofReal]
      rw [← Finset.sum_div, hss]
      exact div_self he.ne'
    · intro j
      field_simp [ne_of_gt hs]

private lemma remove_one_direction (x u : J → ℂ) (hu : energy u = 1) (a d : ℂ) :
    (∑ j, normSq (a * x j - d * u j)) =
      normSq a * (energy x - normSq (coefficient x u)) +
        normSq (a * coefficient x u - d) := by
  have hcross :
      (∑ j, ((a * x j) * conj (d * u j)).re) =
        (a * coefficient x u * conj d).re := by
    rw [← Complex.re_sum]
    congr 1
    simp only [coefficient, Finset.mul_sum, Finset.sum_mul, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [normSq_sub, normSq_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcross]
  change normSq a * energy x + normSq d * energy u - _ = _
  rw [hu]
  ring

/-- Every nonempty group of orthonormal columns retains all but one unit of
mass after a rank-one term is subtracted. The weights are indexed by the
original source coordinates. The hypothesis on the row sums holds whenever
the columns are an orthonormal subfamily of a unitary basis. -/
theorem block_column_weights [Nonempty J] [DecidableEq J]
    (Q : Matrix ι J ℂ) (hQ : Qᴴ * Q = 1)
    (hrow : ∀ i, (∑ j, normSq (Q i j)) ≤ 1)
    (a b : ι → ℂ) (h : J → ℂ) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      (∑ i, q i) = (Fintype.card J : ℝ) - 1 ∧
      (∑ i, q i * normSq (a i)) ≤
        ∑ i, ∑ j, normSq (a i * Q i j - b i * h j) := by
  classical
  obtain ⟨u,k,hu,hk⟩ := unit_direction h
  let c : ι → ℂ := fun i => coefficient (Q i) u
  let q : ι → ℝ := fun i => energy (Q i) - normSq (c i)
  have hsumc : ∑ i, normSq (c i) = 1 := by
    have hh := column_isometry_normSq Q hQ (fun j => conj (u j))
    simpa only [Matrix.mulVec, dotProduct, Complex.normSq_conj, ← hu, energy,
      c, coefficient] using hh
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i
    constructor
    · have hh := remove_one_direction (Q i) u hu 1 (c i)
      have hnonneg : 0 ≤ ∑ j, normSq ((1 : ℂ) * Q i j - c i * u j) :=
        Finset.sum_nonneg (fun _ _ => normSq_nonneg _)
      rw [hh] at hnonneg
      simpa [q,c] using hnonneg
    · exact (sub_le_self _ (normSq_nonneg _)).trans (hrow i)
  · change ∑ i, (energy (Q i) - normSq (c i)) = _
    rw [Finset.sum_sub_distrib, hsumc]
    congr 1
    unfold energy
    rw [Finset.sum_comm]
    simp [column_norm Q hQ]
  · apply Finset.sum_le_sum
    intro i _
    simp_rw [hk, ← mul_assoc]
    rw [remove_one_direction (Q i) u hu (a i) (b i * k)]
    exact (mul_comm _ _).le.trans (le_add_of_nonneg_right (normSq_nonneg _))


/-- A row of any rectangular isometry has squared norm at most one. -/
theorem column_row_le_one [DecidableEq J] (Q : Matrix ι J ℂ)
    (hQ : Qᴴ * Q = 1) (i : ι) : (∑ j, normSq (Q i j)) ≤ 1 := by
  classical
  let v := fun j => conj (Q i j)
  let S := ∑ j, normSq (Q i j)
  have hv : (Q *ᵥ v) i = (S : ℂ) := by
    simp [Matrix.mulVec, dotProduct, v, S, Complex.mul_conj, Complex.ofReal_sum]
  have hle : normSq ((Q *ᵥ v) i) ≤ ∑ l, normSq ((Q *ᵥ v) l) :=
    Finset.single_le_sum (fun _ _ => normSq_nonneg _) (Finset.mem_univ i)
  rw [hv, Complex.normSq_ofReal, column_isometry_normSq Q hQ] at hle
  simp only [v, Complex.normSq_conj] at hle
  change S * S ≤ S at hle
  change S ≤ 1
  nlinarith [sq_nonneg (S - 1)]

omit [Fintype J] in
/-- Sum of nearest distances for any chosen set of columns. The estimate uses
the actual cardinality of the group, including empty and singleton groups. -/
theorem block_column_nearest [DecidableEq J] (Q : Matrix ι J ℂ)
    (hQ : Qᴴ * Q = 1) (s : Finset J) (a b : ι → ℂ) (h : J → ℂ) :
    Schoenberg.nearestSum (s.card - 1) (fun i => normSq (a i)) ≤
      ∑ j ∈ s, ∑ i, normSq (a i * Q i j - b i * h j) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  haveI : Nonempty s := hs.to_subtype
  let R : Matrix ι s ℂ := fun i j => Q i j.1
  have hR : Rᴴ * R = 1 := by
    ext j k
    have hh := congrArg (fun M : Matrix J J ℂ => M j.val k.val) hQ
    simpa [R, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using hh
  obtain ⟨q,hq,hsum,hle⟩ :=
    block_column_weights R hR (column_row_le_one R hR) a b (fun j => h j.val)
  have hmass : (∑ i, q i) = ((s.card - 1 : ℕ) : ℝ) := by
    rw [hsum, Fintype.card_coe, Nat.cast_sub (Nat.succ_le_of_lt hs.card_pos)]
    simp
  refine (Schoenberg.nearestSum_le_weighted_of_mass _ _ q (fun i => (hq i).1)
    (fun i => (hq i).2) hmass).trans ?_
  rw [Finset.sum_comm] at hle
  rw [← Finset.sum_coe_sort s (fun j => ∑ i, normSq (a i * Q i j - b i * h j))]
  exact hle

end SchoenbergStarter

end

/-! ## SchoenbergStarter.CoordinateEnergy -/

section

open Matrix PolynomialGeometry.CompressionDet
open scoped BigOperators Matrix

namespace SchoenbergStarter

/-- Ambient coordinates of a compressed residual.  The removed component is a
multiple of the same source vector in every column. -/
theorem lifted_column {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) :
    ∃ h : Fin d → ℂ, ∀ i j,
      α i * Q i j = b i * h j + (Q * (Qᴴ * diagonal α * Q)) i j := by
  let U := sourceCoordinates d b Q
  let A := diagonal α * Q
  have hU : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp (sourceCoordinates_unitary d b Q hb hQ hbQ)
  have hfactor : A = U * (Uᴴ * A) := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  refine ⟨fun j => (Uᴴ * A) 0 j, ?_⟩
  intro i j
  have hij := congrArg (fun T : Matrix (Fin (d+1)) (Fin d) ℂ => T i j) hfactor
  change A i j = ∑ k, U i k * (Uᴴ * A) k j at hij
  rw [Fin.sum_univ_succ] at hij
  rw [show α i * Q i j = A i j from (Matrix.diagonal_mul α Q i j).symm, Matrix.mul_assoc]
  simpa only [A, Matrix.diagonal_mul, U, sourceCoordinates_zero, sourceCoordinates_succ,
    Matrix.mul_apply, Matrix.conjTranspose_apply] using hij

/-- The energy left in column j after removing its diagonal term, expressed
in ambient coordinates.  No ordering of columns with the same diagonal is needed. -/
theorem residual_column_energy {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (h : Fin d → ℂ)
    (hl : ∀ i j, α i * Q i j = b i * h j + (Q * H) i j) (j : Fin d) :
    ∑ i, Complex.normSq ((α i - H j j) * Q i j - b i * h j) =
      ∑ k, Complex.normSq ((H - diagonal (fun l => H l l)) k j) := by
  let R := H - diagonal (fun l => H l l)
  have hv (i) : (α i - H j j) * Q i j - b i * h j = (Q * R) i j := by
    simp only [R, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_diagonal]
    rw [sub_mul, hl]
    ring
  simp_rw [hv]
  exact column_isometry_normSq Q hQ (fun k => R k j)

/-- Per-column separation of the diagonal of a centred compression. -/
theorem centered_energy_parts {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) :
    (∑ j, ∑ k, Complex.normSq ((H - diagonal (fun _ => c) : Matrix (Fin d) (Fin d) ℂ) k j)) =
    (∑ j, ∑ k, Complex.normSq ((H - diagonal (fun l => H l l)) k j)) +
      ∑ j, Complex.normSq (H j j - c) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun k => Complex.normSq ((H - diagonal (fun l => H l l)) k j)) (Finset.mem_univ j)]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, sub_self, map_zero, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hi)]

end SchoenbergStarter

end

/-! ## SchoenbergStarter.Correction -/

section

open scoped BigOperators
noncomputable section

namespace SchoenbergStarter

variable {I J : Type*} [Fintype I] [Fintype J]

/-- For every distinct genuine critical position of multiplicity r, add the squares
of its r−1 smallest distances to distinct source locations. -/
def correction (α : I → ℂ) (r : Multiset ℂ) : ℝ :=
  ∑ w ∈ r.toFinset, Schoenberg.nearestSum (r.count w - 1)
    (fun i => Complex.normSq (α i - w))

theorem count_diagonal_fiber (diagVal : J → ℂ) (w : ℂ) :
    (Finset.univ.val.map diagVal).count w = (Finset.univ.filter (fun j => diagVal j = w)).card := by
  classical
  rw [Multiset.count_map]
  simp only [Finset.card, Finset.filter_val, eq_comm (a := w)]

/-- Sum the pointwise bounds, including any additional allowance established
at individual genuinely repeated positions. -/
theorem correction_add_allowance_le (α : I → ℂ) (diagVal : J → ℂ) (e : J → ℝ)
    (bonus : ℂ → ℝ) (h : ∀ w ∈ Finset.univ.image diagVal,
      let s := Finset.univ.filter (fun j => diagVal j = w)
      Schoenberg.nearestSum (s.card - 1) (fun i => Complex.normSq (α i - w)) + bonus w ≤
        ∑ j ∈ s, e j) :
    correction α (Finset.univ.val.map diagVal) + (∑ w ∈ Finset.univ.image diagVal, bonus w) ≤
      ∑ j, e j := by
  classical
  unfold correction
  rw [Multiset.toFinset_map, Finset.val_toFinset, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ w ∈ Finset.univ.image diagVal, ∑ j ∈ Finset.univ.filter (fun j => diagVal j = w), e j := by
      apply Finset.sum_le_sum
      intro w hw
      rw [count_diagonal_fiber]
      exact h w hw
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem diagVal) e

/-- The unrefined estimate has zero additional term at each position. -/
theorem correction_le_sum_columns (α : I → ℂ) (diagVal : J → ℂ) (e : J → ℝ)
    (h : ∀ w ∈ Finset.univ.image diagVal,
      let s := Finset.univ.filter (fun j => diagVal j = w)
      Schoenberg.nearestSum (s.card - 1) (fun i => Complex.normSq (α i - w)) ≤
        ∑ j ∈ s, e j) :
    correction α (Finset.univ.val.map diagVal) ≤ ∑ j, e j := by
  simpa using correction_add_allowance_le α diagVal e (fun _ => 0) (by simpa using h)

/-- Summing a function over the multiset of diagonal entries preserves repetitions. -/
theorem sum_map_columns {M : Type*} [AddCommMonoid M] (diagVal : J → ℂ) (f : ℂ → M) :
    ((Finset.univ.val.map diagVal).map f).sum = ∑ j, f (diagVal j) := by
  rw [Multiset.map_map]
  rfl

/-- The correction uses distinct locations independent of how they are indexed. -/
theorem correction_equiv (e : I ≃ J) (α : J → ℂ) (r : Multiset ℂ) :
    correction (fun i => α (e i)) r = correction α r := by
  classical
  unfold correction
  apply Finset.sum_congr rfl
  intro w _
  exact Schoenberg.nearestSum_equiv e _ (fun j => Complex.normSq (α j - w))

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.SchurAccounting -/

section

/-! Exact energy accounting shared by the distance bound and its radial refinement. -/
open scoped BigOperators Matrix
open Matrix PolynomialGeometry PolynomialGeometry.CompressionDet
namespace SchoenbergStarter

noncomputable def residualEnergy {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) : ℝ :=
  ∑ k, Complex.normSq ((H - diagonal (fun l => H l l)) k j)

theorem numerator_roots_diagonal {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (normalizedSource d t i) * Q i j = 0)
    (htri : (Qᴴ * diagonal α * Q).BlockTriangular id) :
    (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      Finset.univ.val.map (fun j => (Qᴴ * diagonal α * Q) j j) := by
  rw [← positive_weight_compression_charpoly d α t Q hpos hQ hbQ]
  exact triangular_roots _ htri

theorem sum_residualEnergy {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (hbQ : ∀ j, ∑ i, star (normalizedSource d t i) * Q i j = 0)
    (htri : (Qᴴ * diagonal α * Q).BlockTriangular id) :
    (∑ j, residualEnergy (Qᴴ * diagonal α * Q) j) =
      (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
        (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
          (fun w => Complex.normSq (w-c))).sum) := by
  have h := compression_frobenius d (fun i => α i-c) (normalizedSource d t) t Q
    (normalizedSource_normalized d t hpos) hQ hbQ
    (fun i => by simpa [hs] using normalizedSource_weight d t hpos i) hc
  rw [compression_sub_center _ c Q hQ, centered_energy_parts] at h
  rw [numerator_roots_diagonal α t hpos Q hQ hbQ htri, sum_map_columns]
  exact eq_sub_iff_add_eq.mpr h

theorem fiber_ambient_eq {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (h : Fin d → ℂ)
    (hl : ∀ i j, α i * Q i j = b i * h j + (Q * H) i j) (w : ℂ) :
    let s := Finset.univ.filter (fun j => H j j = w)
    (∑ j ∈ s, ∑ i, Complex.normSq ((α i - w) * Q i j - b i * h j)) =
       ∑ j ∈ s, residualEnergy H j := by
  intro s
  apply Finset.sum_congr rfl
  intro j hj
  have hjw : H j j = w := (Finset.mem_filter.mp hj).2
  rw [← hjw]
  exact residual_column_energy α b Q H hQ h hl j

theorem nearest_le_fiber_energy {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (h : Fin d → ℂ)
    (hl : ∀ i j, α i * Q i j = b i * h j + (Q * H) i j) (w : ℂ) :
    let s := Finset.univ.filter (fun j => H j j = w)
    Schoenberg.nearestSum (s.card - 1) (fun i => Complex.normSq (α i-w)) ≤
      ∑ j ∈ s, residualEnergy H j := by
  intro s
  exact (block_column_nearest Q hQ s (fun i => α i - w) b h).trans_eq
    (fiber_ambient_eq α b Q H hQ h hl w)

end SchoenbergStarter

end

/-! ## SchoenbergStarter.Grouped -/

section

/-! The multiplicity correction for a finite Cauchy transform with positive
normalized masses. All spectral data and column groups are constructed in the proof. -/

open scoped Matrix BigOperators
open Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

/-- Multiplicity correction for positive masses of total mass one, centred at c. -/
theorem grouped_corrected_inequality {d : ℕ} (α : Fin (d+1) → ℂ)
    (t : Fin (d+1) → ℝ) (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1)
    (c : ℂ) (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) :
    correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots ≤
      (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
        (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
          (fun w => Complex.normSq (w-c))).sum) := by
  classical
  let b := normalizedSource d t
  have hb : ∑ i, star (b i) * b i = 1 := normalizedSource_normalized d t hpos
  obtain ⟨Q, hQ, hbQ, htri⟩ := schur_source_columns b α hb
  let H := Qᴴ * diagonal α * Q
  obtain ⟨h, hl⟩ := lifted_column α b Q hb hQ hbQ
  rw [← sum_residualEnergy α t hpos hs c hc Q hQ hbQ htri,
    numerator_roots_diagonal α t hpos Q hQ hbQ htri]
  apply correction_le_sum_columns α (fun j => H j j) (residualEnergy H)
  exact fun w _ => nearest_le_fiber_energy α b Q H hQ h hl w

end SchoenbergStarter

end

/-! ## SchoenbergStarter.StepOne -/

section

/-! The corrected Schoenberg inequality for a polynomial supplied as the only input. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry

namespace SchoenbergStarter

/-- Critical roots which are not inherited, with their actual derivative multiplicities. -/
def genuineCriticalRoots (p : ℂ[X]) : Multiset ℂ :=
  p.derivative.roots.filter fun w => p.eval w ≠ 0

/-- For each distinct genuine critical position of order r, take the sum of
the r−1 smallest squared distances to *distinct* polynomial roots. -/
def polynomialCorrection (p : ℂ[X]) : ℝ :=
  correction (fun z : ↥p.roots.toFinset => (z : ℂ)) (genuineCriticalRoots p)

/-- Original centred second-moment deficit of a polynomial and its derivative. -/
def polynomialDeficit (p : ℂ[X]) : ℝ :=
  ((p.natDegree : ℝ) - 2) * rootVariance p -
    (p.derivative.roots.map fun w => Complex.normSq (w - rootCentroid p)).sum

/-- Multiplicity-corrected Schoenberg inequality. The roots, their
multiplicities, the centroid, and both sides are determined by p. -/
theorem polynomial_corrected_schoenberg (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    polynomialCorrection p ≤ polynomialDeficit p := by
  classical
  obtain ⟨d, e, hm, _, hp⟩ := exists_root_enumeration p (by omega)
  let α (i : Fin (d+1)) : ℂ := e i
  let m (i : Fin (d+1)) := p.roots.count (α i)
  let q := Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))
  let c := rootCentroid p
  change ∀ i, 0 < m i at hm
  change p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ α m at hp
  have hα : Function.Injective α := Subtype.val_injective.comp e.injective
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hn
  have ha := leadingCoeff_ne_zero.mpr hp0
  have hc : c = ∑ i, (rootWeight m i : ℂ) * α i :=
    (congrArg rootCentroid hp).trans (source_centroid α m _ ha)
  have hs := sum_rootWeight m hm
  have hc0 : ∑ i, (rootWeight m i : ℂ) * (α i - c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← hc, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul, sub_self]
  have hbound := grouped_corrected_inequality α (rootWeight m) (rootWeight_pos m hm) hs c hc0
  have hg := genuine_derivative_roots_eq α hα m hm p.leadingCoeff ha
  have hΔ := polynomial_deficit_eq α m hm p.leadingCoeff ha c
  have hv := source_variance α m p.leadingCoeff ha
  dsimp only at hg hΔ hv
  rw [← hp] at hg hΔ hv
  calc
    polynomialCorrection p = correction α (genuineCriticalRoots p) :=
      (correction_equiv e (fun z : ↥p.roots.toFinset => (z : ℂ)) (genuineCriticalRoots p)).symm
    _ = correction α q.roots := congrArg (correction α) hg
    _ ≤ _ := hbound
    _ = polynomialDeficit p := by
      unfold polynomialDeficit
      rw [hv]
      exact hΔ.symm

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.PolygonConverse -/

section

/-! Root polynomials of translated regular polygons and equality for their powers. -/

open scoped BigOperators
open Polynomial PolynomialGeometry

noncomputable section
namespace SchoenbergStarter

private theorem polygonBase_monic (K : ℕ) (hK : 0 < K) (w B : ℂ) :
    ((X - C w) ^ K - C B).Monic := by
  simpa using (monic_X_pow_sub_C B hK.ne').comp_X_sub_C w

/-- K distinct roots with the same Kth power about a centre exhaust
the roots of the corresponding monic binomial. -/
theorem polygon_product_of_common_power {K : ℕ} (α : Fin K → ℂ) (hα : Function.Injective α)
    (w B : ℂ) (hK : 0 < K) (hp : ∀ i, (α i - w)^K = B) :
    (∏ i, (X - C (α i))) = (X - C w)^K - C B := by
  classical
  let q := (X - C w)^K - C B
  let s := Finset.univ.val.map α
  have hq : q.Monic := polygonBase_monic K hK w B
  have hcard : q.roots.card = K := by
    simp [card_roots_complex, q, natDegree_sub_C, natDegree_pow]
  have hle : s ≤ q.roots := by
    apply (Multiset.le_iff_subset (Multiset.Nodup.map hα Finset.univ.nodup)).mpr
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    apply (mem_roots hq.ne_zero).mpr
    simpa [q, Polynomial.IsRoot] using sub_eq_zero.mpr (hp i)
  have hs := Multiset.eq_of_le_of_card_le hle (by simp [hcard, s])
  rw [← show (s.map (fun z : ℂ => X - C z)).prod = ∏ i, (X - C (α i)) by
    simp only [s, Multiset.map_map]; rfl]
  rw [hs]
  exact (eq_prod_roots_of_monic_of_splits_id hq (IsAlgClosed.splits q)).symm

/-- The prescribed constant root multiplicity turns the monic source product
into the claimed power of the translated binomial. -/
theorem polygon_factorization_of_common_power {K m : ℕ} (α : Fin K → ℂ)
    (hα : Function.Injective α) (w B A : ℂ) (hK : 0 < K)
    (hp : ∀ i, (α i - w)^K = B) :
    C A * Source.sourcePolynomial Finset.univ α (fun _ => m) =
      C A * ((X - C w)^K - C B)^m := by
  unfold Source.sourcePolynomial
  rw [Finset.prod_pow, polygon_product_of_common_power α hα w B hK hp]

/-- Undo the translation and scaling in the unit-circle moment argument.
The common binomial constant is the Kth power of any chosen nonzero displacement. -/
theorem polygon_factorization_of_unit_ratios {K m : ℕ} (α : Fin K → ℂ)
    (hα : Function.Injective α) (w A : ℂ) (i₀ : Fin K)
    (h₀ : α i₀ ≠ w) (hunit : ∀ i, ((α i - w) / (α i₀ - w)) ^ K = 1) :
    (α i₀ - w)^K ≠ 0 ∧
      C A * Source.sourcePolynomial Finset.univ α (fun _ => m) =
        C A * ((X - C w)^K - C ((α i₀ - w)^K))^m := by
  have hB := pow_ne_zero K (sub_ne_zero.mpr h₀)
  refine ⟨hB, polygon_factorization_of_common_power α hα w _ A (Nat.zero_lt_of_lt i₀.isLt) ?_⟩
  intro i
  exact (div_eq_one_iff_eq hB).mp (by simpa only [div_pow] using hunit i)

private theorem polygon_radius_sum (s : Multiset ℂ) (f : ℂ → ℝ) (R : ℝ)
    (hR : ∀ z ∈ s, f z = R) : (s.map f).sum = s.card * R := by
  rw [Multiset.map_congr rfl (g := fun _ => R) hR]
  simp [nsmul_eq_mul]

private theorem nearest_sum_constant {ι : Type*} [Fintype ι] (k : ℕ)
    (R : ℝ) (hk : k ≤ Fintype.card ι) :
    Schoenberg.nearestSum k (fun _ : ι => R) = k * R := by
  obtain ⟨s, hs, he, _⟩ := Schoenberg.nearestSum_spec k (fun _ : ι => R) hk
  simpa [hs, nsmul_eq_mul] using he

/-- Every nonzero multiple of a positive power of a translated regular-polygon
polynomial attains the corrected Schoenberg bound. -/
theorem polygon_polynomial_equality (K m : ℕ) (hK : 3 ≤ K) (hm : 0 < m)
    (w B A : ℂ) (hB : B ≠ 0) (hA : A ≠ 0) :
    polynomialDeficit (C A * ((X - C w)^K - C B)^m) =
    polynomialCorrection (C A * ((X - C w)^K - C B)^m) := by
  classical
  let L : ℂ[X] := X - C w
  let q : ℂ[X] := L^K - C B
  let p := C A * q ^ m
  change polynomialDeficit p = polynomialCorrection p
  have hK' : 0 < K := by omega
  have hK1 : K-1 ≠ 0 := by omega
  have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK'.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hl0 : L ≠ 0 := X_sub_C_ne_zero w
  have hq : q.Monic := polygonBase_monic K hK' w B
  have hdL : (L^K).natDegree = K := by simp [L, natDegree_pow]
  have hdq : q.natDegree = K := by rw [show q = L^K - C B from rfl, natDegree_sub_C, hdL]
  have hdp : p.natDegree = K*m := by simp [p, natDegree_C_mul hA, natDegree_pow, hdq, Nat.mul_comm]
  have hcq : q.roots.card = K := (card_roots_complex q).trans hdq
  have hroot (z : ℂ) (hz : z ∈ q.roots) : (z-w)^K = B := by
    apply sub_eq_zero.mp
    simpa [q, L, Polynomial.IsRoot] using isRoot_of_mem_roots hz
  have hsep (z : ℂ) (hz : z ∈ q.roots) : z ≠ w := by
    rintro rfl
    simpa [hK'.ne', hB.symm] using hroot z hz
  have hdq' : q.derivative = C (K : ℂ) * L ^ (K-1) := by
    simp [q, derivative_pow, L]
  have hnodup : q.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_contra! hh
    have hmz : 1 < q.rootMultiplicity z := by simpa only [count_roots] using hh
    have he := ((one_lt_rootMultiplicity_iff_isRoot hq.ne_zero).mp hmz).2
    have hzw := hsep z (Multiset.count_pos.mp (by omega))
    simp [Polynomial.IsRoot, hdq', L, hKC, sub_ne_zero.mpr hzw] at he
  have hsum : q.roots.sum = (K:ℂ) * w := by
    have hdlpos : 0 < (L^K).natDegree := by rwa [hdL]
    have hdqpos : 0 < q.natDegree := by rwa [hdq]
    have hnext : q.nextCoeff = (L ^ K).nextCoeff := by
      rw [nextCoeff_of_natDegree_pos hdqpos, nextCoeff_of_natDegree_pos hdlpos,
        hdq, hdL, show q = L^K - C B from rfl, coeff_sub, coeff_C]
      simp [hK1]
    rw [(monic_X_sub_C w).nextCoeff_pow K, nextCoeff_X_sub_C, nsmul_eq_mul] at hnext
    rw [nextCoeff_eq_neg_sum_roots_of_monic_of_splits hq (IsAlgClosed.splits q)] at hnext
    linear_combination -hnext
  have hpr : p.roots = m • q.roots := by rw [show p = C A * q ^ m from rfl, roots_C_mul _ hA, roots_pow]
  have hc : rootCentroid p = w := by
    unfold rootCentroid
    rw [hpr, Multiset.sum_nsmul, nsmul_eq_mul, hsum, hdp, Nat.cast_mul]
    field_simp
  have hder : p.derivative.roots = (m-1) • q.roots + Multiset.replicate (K-1) w := by
    have hh : p.derivative = C (A * m * K) * (q^(m-1)*L^(K-1)) := by
      simp only [p, derivative_C_mul, derivative_pow, hdq', C_mul]
      ring
    rw [hh, roots_C_mul _ (mul_ne_zero (mul_ne_zero hA hmC) hKC),
      roots_mul (mul_ne_zero (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hl0)), roots_pow, roots_pow]
    simp [L, Multiset.nsmul_singleton]
  have hmem (z : ℂ) : z ∈ p.roots ↔ z ∈ q.roots := by simp [hpr, Multiset.mem_nsmul, hm.ne']
  have hnp : p ≠ 0 := mul_ne_zero (C_ne_zero.mpr hA) (pow_ne_zero _ hq.ne_zero)
  have haway : p.eval w ≠ 0 := fun he => hsep w ((hmem w).mp ((mem_roots hnp).mpr he)) rfl
  have hgen : genuineCriticalRoots p = Multiset.replicate (K-1) w := by
    unfold genuineCriticalRoots
    rw [hder, Multiset.filter_add, Multiset.filter_eq_nil.mpr, zero_add, Multiset.filter_eq_self.mpr]
    · intro a ha
      exact Multiset.eq_of_mem_replicate ha ▸ haway
    · intro z hz
      exact not_not.mpr (isRoot_of_mem_roots ((hmem z).mpr (Multiset.mem_nsmul.mp hz).2))
  obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero (s := q.roots) (by
    intro h; rw [h, Multiset.card_zero] at hcq; omega)
  let R := Complex.normSq (u-w)
  have hR (z : ℂ) (hz : z ∈ q.roots) : Complex.normSq (z-w) = R := by
    have he := congrArg Complex.normSq ((hroot z hz).trans (hroot u hu).symm)
    simp only [map_pow] at he
    exact (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hK'.ne').mp he
  have hsumR := polygon_radius_sum q.roots _ R hR
  rw [hcq] at hsumR
  have hvar : rootVariance p = R := by
    unfold rootVariance
    rw [hc, hpr, Multiset.map_nsmul, Multiset.sum_nsmul, hsumR, hdp, nsmul_eq_mul, Nat.cast_mul]
    have hkR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK'.ne'
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  have hcrit : (p.derivative.roots.map (fun z => Complex.normSq (z-w))).sum =
      ((m-1:ℕ):ℝ) * ((K:ℝ)*R) := by
    rw [hder, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul, hsumR]
    simp [nsmul_eq_mul]
  have hpcard : Fintype.card ↥p.roots.toFinset = K := by
    have hset : p.roots.toFinset = q.roots.toFinset := by ext z; simpa using hmem z
    simp [Fintype.card_coe, hset, Multiset.toFinset_card_of_nodup hnodup, hcq]
  have hcorr : polynomialCorrection p = ((K-2:ℕ):ℝ) * R := by
    unfold polynomialCorrection correction
    rw [hgen, Multiset.toFinset_replicate, if_neg hK1, Finset.sum_singleton]
    have he : (fun z : ↥p.roots.toFinset => Complex.normSq ((z:ℂ)-w)) = fun _ => R :=
      funext fun z => hR z ((hmem z).mp (Multiset.mem_toFinset.mp z.property))
    rw [he, Multiset.count_replicate, if_pos rfl, nearest_sum_constant]
    · congr 2
    · rw [hpcard]
      omega
  unfold polynomialDeficit
  rw [hc, hvar, hcrit, hcorr, hdp, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ K),
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat]
  ring

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.ControlDeadbeat -/

section

/-! Exact settling time on the zero-output state space of an equally weighted pole polygon.
The proof applies to any ordering of the vertices and any nonzero complex scale. -/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open Polynomial PolynomialGeometry PolynomialGeometry.CompressionDet Matrix

namespace SchoenbergStarter.Control

/-- The input vector for uniform residues, normalized to have squared norm one. -/
def uniformInput (d : ℕ) : Fin (d+1) → ℂ := normalizedSource d (fun _ => 1)

private theorem polygon_numerator {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (B : ℂ) (hpow : ∀ i, α i ^ (d+1) = B) :
    Source.numerator Finset.univ α (fun _ => (1:ℂ)) = X^d := by
  have hprod := polygon_product_of_common_power α hα 0 B (by omega) (by simpa using hpow)
  simp only [map_zero, sub_zero] at hprod
  have he := Source.derivative_sourcePolynomial Finset.univ α (fun _ => 1) (by simp)
  simp only [Source.sourcePolynomial, pow_one, Source.inheritedFactor, Nat.cast_one,
    Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one] at he
  rw [hprod, derivative_sub, derivative_C, sub_zero] at he
  simp only [derivative_X_pow, Nat.add_sub_cancel] at he
  have hm : Source.mass Finset.univ (fun _ : Fin (d+1) => (1 : ℂ)) = ((d+1 : ℕ) : ℂ) := by
    simp [Source.mass]
  rw [Source.numerator, ← he, hm, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), map_one, one_mul]

private theorem polygon_compression_charpoly {d : ℕ} (α : Fin (d+1) → ℂ)
    (hα : Function.Injective α) (B : ℂ) (hpow : ∀ i, α i ^ (d+1) = B) :
    (compressionOp (uniformInput d) α).charpoly = X^d := by
  classical
  let b := uniformInput d
  have hb := normalizedSource_normalized d (fun _ => 1) (by simp)
  let v := (stdOrthonormalBasis ℂ (sourcePerp b)).reindex (finCongr (sourcePerp_finrank b hb))
  rw [← LinearMap.charpoly_toMatrix (compressionOp b α) v.toBasis, compressionOp_toMatrix,
    positive_weight_compression_charpoly d α (fun _ => 1) _ (by simp)
      (basisColumns_gram v) (basisColumns_orthogonal v)]
  simpa using polygon_numerator α hα B hpow

/-- For a centered regular polygon with nonzero radius, the compressed diagonal map
has nilpotency index exactly the number of poles minus one. The second conclusion
gives a starting state that still has not settled one sampling step earlier. -/
theorem centered_polygon_deadbeat {d : ℕ} (hd : 0 < d) (α : Fin (d+1) → ℂ)
    (hα : Function.Injective α) (B : ℂ) (hB : B ≠ 0) (hpow : ∀ i, α i ^ (d+1) = B) :
    let b := uniformInput d
    let H := compressionOp b α
    H ^ d = 0 ∧ ∃ x : sourcePerp b, (H ^ (d-1)) x ≠ 0 := by
  classical
  let b := uniformInput d
  let H := compressionOp b α
  change H ^ d = 0 ∧ ∃ x : sourcePerp b, (H ^ (d-1)) x ≠ 0
  have hc := LinearMap.aeval_self_charpoly H
  rw [polygon_compression_charpoly α hα B hpow] at hc
  refine ⟨by simpa using hc, ?_⟩
  have hnonzero (i) : α i ≠ 0 := by
    intro hi
    exact hB (by simpa [hi] using (hpow i).symm)
  have hcard : (d:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hn := polygon_numerator α hα B hpow
  have hw := Source.moments_vanish_of_numerator_dvd Finset.univ α (fun _ => (1:ℂ))
    0 d (by simpa [Source.mass] using hcard) (fun i _ => (hnonzero i).symm) (by simp [hn])
  have moment (k : ℕ) (hk : k < d) : ∑ i, 1 / α i ^ (k+1) = 0 := by
    have h := hw k hk
    simp only [zero_sub] at h
    calc
      _ = ∑ i, ((-1:ℂ)^(k+1)) * (1 / (-α i)^(k+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [neg_eq_neg_one_mul (α i), mul_pow]
        field_simp [hnonzero]
      _ = 0 := by rw [← Finset.mul_sum, h, mul_zero]
  let u (k : ℕ) : EuclideanSpace ℂ (Fin (d+1)) :=
    WithLp.toLp 2 (fun i => b i / α i ^ (k+1))
  have mem (k : ℕ) (hk : k < d) : u k ∈ sourcePerp b := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, (b i / α i^(k+1)) * star (b i)) = 0
    have hb (i) : star (b i) * b i = ((d+1 : ℕ) : ℂ)⁻¹ := by
      simpa [b,uniformInput] using normalizedSource_weight d (fun _ => 1) (by simp) i
    calc
      _ = ∑ i, ((d+1 : ℕ):ℂ)⁻¹ * (1 / α i^(k+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hb i]
        ring
      _ = 0 := by rw [← Finset.mul_sum, moment k hk, mul_zero]
  let x (k : ℕ) (hk : k < d) : sourcePerp b := ⟨u k, mem k hk⟩
  have step (k : ℕ) (hk : k+1 < d) : H (x (k+1) hk) = x k (by omega) := by
    have he : toEuclideanLin (diagonal α) (u (k+1)) = u k := by
      ext i
      change (toEuclideanLin (diagonal α) (u (k+1))) i = b i / α i ^ (k+1)
      simp [toEuclideanLin_apply, mulVec, dotProduct, diagonal, u]
      rw [pow_succ (α i) (k+1)]
      field_simp [hnonzero]
    change (sourcePerp b).orthogonalProjection ((toEuclideanLin (diagonal α)) (u (k+1))) = _
    rw [he]
    exact Submodule.orthogonalProjection_mem_subspace_eq_self (x k (by omega))
  have reaches (k : ℕ) (hk : k < d) : (H^k) (x k hk) = x 0 hd := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, step n hk, ih (by omega)]
  have htop : d-1 < d := by omega
  refine ⟨x (d-1) htop, ?_⟩
  rw [reaches (d-1) htop]
  intro hz
  have h := congrArg (fun v : sourcePerp b => v.val 0) hz
  have hb : b 0 ≠ 0 := by
    have hp := normalizedSource_weight d (fun _ => 1) (by simp) 0
    change star (b 0) * b 0 = _ at hp
    intro he
    simp [he] at hp
    exact hcard hp.symm
  change b 0 / (α 0)^1 = 0 at h
  exact (div_ne_zero hb (pow_ne_zero 1 (hnonzero 0))) h

end SchoenbergStarter.Control

end
end

/-! ## SchoenbergStarter.BoundaryCrossingRay -/

section

/-! A nonconstant holomorphic disk map taking the centre to zero meets
every ray in a nonzero boundary value. -/

open Set Metric

namespace SchoenbergStarter.Crossing

private theorem advance_in_open {s : Set ℂ} (hs : IsOpen s)
    (v : ℂ) (t : ℝ) (ht : (t : ℂ)*v ∈ s) :
    ∃ t' : ℝ, t < t' ∧ (t' : ℂ)*v ∈ s := by
  have hc : Continuous (fun u : ℝ => (u : ℂ)*v) := by fun_prop
  have hp := hs.preimage hc
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hp t ht
  refine ⟨t+ε/2, by linarith, hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity : 0 < ε/2)]
  linarith

/-- There is a boundary input on each prescribed nonzero ray of unit direction. -/
theorem disk_boundary_ray (g : ℂ → ℂ)
    (hc : ContinuousOn g (closedBall 0 1)) (hd : DifferentiableOn ℂ g (ball 0 1))
    (hzero : g 0 = 0) (hn : ∃ z ∈ ball (0:ℂ) 1, g z ≠ 0)
    (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ g z = (t : ℂ)*v := by
  have h0 : (0 : ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  let U := g '' ball (0:ℂ) 1
  let K := g '' closedBall (0:ℂ) 1
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have hKU : IsCompact K := (isCompact_closedBall (0:ℂ) 1).image_of_continuousOn hc
  have hU : IsOpen U := by
    have h := (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0:ℂ) (1:ℝ)).isPreconnected
    rcases h with ⟨a, ha⟩ | hop
    · obtain ⟨z, hz, hgz⟩ := hn
      exact (hgz ((ha z hz).trans ((ha 0 h0).symm.trans hzero))).elim
    · exact hop _ (Subset.rfl) isOpen_ball
  have hzeroU : (0:ℂ) ∈ U := ⟨0,h0,hzero⟩
  obtain ⟨r, hr, hrU⟩ := advance_in_open hU v 0 (by simpa using hzeroU)
  obtain ⟨y, _, hmax⟩ := hKU.exists_isMaxOn ⟨0, hUK hzeroU⟩
    (continuous_norm.continuousOn : ContinuousOn (norm : ℂ → ℝ) K)
  let along : ℝ → ℂ := fun t => (t : ℂ)*v
  have ha : Continuous along := by dsimp [along]; fun_prop
  let T := Icc (0:ℝ) ‖y‖ ∩ along ⁻¹' K
  have hT : IsCompact T := isCompact_Icc.inter_right (hKU.isClosed.preimage ha)
  have htmem (s : ℝ) (hs : 0 ≤ s) (hsK : along s ∈ K) : s ∈ T := by
    have bound := (isMaxOn_iff.mp hmax) _ hsK
    change ‖(s : ℂ)*v‖ ≤ ‖y‖ at bound
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, hv, mul_one] at bound
    exact ⟨⟨hs,bound⟩,hsK⟩
  have hrT := htmem r hr.le (hUK hrU)
  obtain ⟨t, ht, htmax⟩ := hT.exists_isMaxOn ⟨r,hrT⟩ continuous_id.continuousOn
  have htpos : 0 < t := hr.trans_le ((isMaxOn_iff.mp htmax) _ hrT)
  obtain ⟨z, hz, hgz⟩ := ht.2
  refine ⟨z, ?_, t, htpos, hgz⟩
  have hzle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  refine hzle.antisymm (not_lt.mp ?_)
  intro hlt
  have hzinner : z ∈ ball (0:ℂ) 1 := by simpa [Metric.mem_ball] using hlt
  obtain ⟨s, hts, hs⟩ := advance_in_open hU v t ⟨z, hzinner, hgz⟩
  exact hts.not_ge ((isMaxOn_iff.mp htmax) _ (htmem s (htpos.trans hts).le (hUK hs)))

end SchoenbergStarter.Crossing

end

/-! ## SchoenbergStarter.BoundaryCrossingReverse -/

section

/-! Reversing the variable extends the exterior rational function across the
closed disk. Its numerator vanishes at zero and its denominator has no zeros there. -/

open Polynomial Metric

namespace SchoenbergStarter.Crossing

private theorem reflect_eval_inv (Q : ℂ[X]) (n : ℕ) (hn : Q.natDegree ≤ n)
    (b : ℂ) (hb : b ≠ 0) :
    (reflect n Q).eval b⁻¹ * b^n = Q.eval b := by
  letI := invertibleOfNonzero hb
  simpa only [invOf_eq_inv, eval₂_id] using eval₂_reflect_mul_pow (RingHom.id ℂ) b n Q hn

private theorem reverse_nonzero_on_disk (P : ℂ[X]) (hP : P ≠ 0)
    (hroot : ∀ z : ℂ, P.IsRoot z → ‖z‖ < 1)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : P.reverse.eval z ≠ 0 := by
  by_cases h0 : z = 0
  · subst z
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hP
  · intro h
    have hr := reflect_eval_inv P _ le_rfl z⁻¹ (inv_ne_zero h0)
    rw [inv_inv] at hr
    change P.reverse.eval z * _ = _ at hr
    rw [h, zero_mul] at hr
    have hlt := hroot z⁻¹ hr.symm
    rw [norm_inv] at hlt
    exact (not_lt_of_ge ((one_le_inv₀ (norm_pos_iff.mpr h0)).mpr
      (by simpa only [mem_closedBall, dist_zero_right] using hz))) hlt

private theorem reversed_ratio (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X]) (hP : P.natDegree = B)
    (hdeg : N.natDegree ≤ B-2) (b : ℂ) (hb : b ≠ 0) (hden : P.reverse.eval b⁻¹ ≠ 0) :
    (X * reflect (B-2) N).eval b⁻¹ / P.reverse.eval b⁻¹ = b * N.eval b / P.eval b := by
  have hn := reflect_eval_inv N (B-2) hdeg b hb
  have hp := reflect_eval_inv P P.natDegree le_rfl b hb
  change P.reverse.eval b⁻¹ * b ^ P.natDegree = P.eval b at hp
  rw [hP, show B = (B-2)+2 by omega, pow_add] at hp
  rw [← hn, ← hp, eval_mul, eval_X]
  field_simp [hb, hden]

/-- Each ray from zero has a strictly nonzero boundary value of b N(b)/P(b). -/
theorem rational_boundary_ray (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X]) (hN : N ≠ 0)
    (hP : P.natDegree = B) (hdeg : N.natDegree ≤ B-2)
    (hroot : ∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ b : ℂ, ‖b‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ b * N.eval b / P.eval b = (t : ℂ)*v := by
  let Q : ℂ[X] := X * reflect (B-2) N
  let g := fun z : ℂ => Q.eval z / P.reverse.eval z
  have hP0 : P ≠ 0 := fun hp => by simp [hp] at hP; omega
  have hden := reverse_nonzero_on_disk P hP0 hroot
  have hc : ContinuousOn g (closedBall 0 1) :=
    Q.continuous.continuousOn.div P.reverse.continuous.continuousOn hden
  have hd : DifferentiableOn ℂ g (ball 0 1) :=
    Q.differentiableOn.div P.reverse.differentiableOn (fun z hz => hden z (ball_subset_closedBall hz))
  have hg0 : g 0 = 0 := by simp [g, Q]
  have hn : ∃ z ∈ ball (0 : ℂ) 1, g z ≠ 0 := by
    have hQ : Q ≠ 0 := mul_ne_zero X_ne_zero (mt reflect_eq_zero_iff.mp hN)
    have hinf := infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 zero_lt_one)
    obtain ⟨z, hz, hqr⟩ := hinf.exists_notMem_finite (finite_setOf_isRoot hQ)
    exact ⟨z, hz, div_ne_zero hqr (hden z (ball_subset_closedBall hz))⟩
  obtain ⟨z, hz, t, ht, hg⟩ := disk_boundary_ray g hc hd hg0 hn v hv
  have hz0 : z ≠ 0 := fun hz0 => by simp [hz0] at hz
  have hzD : z ∈ closedBall (0 : ℂ) 1 := by simp [mem_closedBall, dist_zero_right, hz]
  have h := reversed_ratio B hB N P hP hdeg z⁻¹ (inv_ne_zero hz0) (by simpa using hden z hzD)
  rw [inv_inv] at h
  exact ⟨z⁻¹, by simp [norm_inv, hz], t, ht, h.symm.trans hg⟩

/-- A negative crossing to remove from the full real crossing count, and a
nonreal value ensuring that its crossing polynomial is not identically zero. -/
theorem rational_boundary_values (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X]) (hN : N ≠ 0)
    (hP : P.natDegree = B) (hdeg : N.natDegree ≤ B-2)
    (hroot : ∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) :
    (∃ b : ℂ, ‖b‖ = 1 ∧ (b * N.eval b / P.eval b).im = 0 ∧ (b * N.eval b / P.eval b).re < 0) ∧
    ∃ b : ℂ, ‖b‖ = 1 ∧ (b * N.eval b / P.eval b).im ≠ 0 := by
  constructor
  · obtain ⟨b, hb, t, ht, he⟩ := rational_boundary_ray B hB N P hN hP hdeg hroot (-1) (by simp)
    exact ⟨b, hb, by simp [he], by simpa [he] using ht⟩
  · obtain ⟨b, hb, t, ht, he⟩ := rational_boundary_ray B hB N P hN hP hdeg hroot Complex.I Complex.norm_I
    exact ⟨b, hb, by simpa [he] using ht.ne'⟩

end SchoenbergStarter.Crossing

end

/-! ## SchoenbergStarter.BoundaryCrossingUpper -/

section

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

end
end

/-! ## SchoenbergStarter.BoundaryCrossingLift -/

section

/-! Passing from a real disk polynomial to a numerator over X^B in Proposition 5.1. -/
noncomputable section
open Polynomial

namespace SchoenbergStarter.Crossing

/-- A zero constant term removes the top degree after reflection. -/
private theorem reflected_lift_degree (n : ℕ) (G : ℝ[X]) (hd : G.natDegree ≤ n+1)
    (hz : G.eval 0 = 0) : (reflect (n+1) G).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_reflect]
  rcases Nat.eq_or_lt_of_le (show n+1 ≤ j by omega) with h | h
  · subst j
    simpa [coeff_zero_eq_eval_zero] using hz
  · rw [revAt_eq_self_of_lt h]
    exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)

/-- Reflecting the coefficients and inverting the boundary parameter preserves
all crossing values. The numerator is a polynomial over the reals. -/
theorem lift_positive_nodes (B : ℕ) (hB : 2 ≤ B) (G : ℝ[X]) (hG : G ≠ 0)
    (hd : G.natDegree = B-1) (h0 : G.eval 0 = 0) (s : Finset ℂ)
    (hs : s.card = 2*B-3)
    (hvals : ∀ z ∈ s, ‖z‖ = 1 ∧ ((G.map Complex.ofRealHom).eval z).im = 0 ∧
      0 < ((G.map Complex.ofRealHom).eval z).re) :
    ∃ (N : ℝ[X]) (v : Finset ℂ), N.eval 0 ≠ 0 ∧ N.natDegree ≤ B-2 ∧ v.card = 2*B-3 ∧
      ∀ b ∈ v, ‖b‖ = 1 ∧ (b*(N.map Complex.ofRealHom).eval b / b^B).im = 0 ∧
        0 < (b*(N.map Complex.ofRealHom).eval b / b^B).re := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n, B = n+2 := ⟨B-2, by omega⟩
  let N := reflect (n+1) G
  have hdeg : G.natDegree = n+1 := by simpa using hd
  have hd' := hdeg.le
  have hN0 : N.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    change (reflect (n+1) G).coeff 0 ≠ 0
    rw [coeff_reflect, revAt_zero, ← hdeg]
    exact leadingCoeff_ne_zero.mpr hG
  let invNode : ℂ ↪ ℂ := ⟨Inv.inv, inv_injective⟩
  refine ⟨N,s.map invNode,hN0,
    by simpa [N] using reflected_lift_degree n G hd' h0, by simpa using hs, ?_⟩
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hb
  obtain ⟨hn, hi, hp⟩ := hvals z hz
  change ‖z⁻¹‖ = 1 ∧ _
  have hz0 : z ≠ 0 := fun h => by simp [h] at hn
  letI := invertibleOfNonzero hz0
  have hr : (N.map Complex.ofRealHom).eval z⁻¹ * z^(n+1) = (G.map Complex.ofRealHom).eval z := by
    simpa only [N, eval_map, invOf_eq_inv] using
      eval₂_reflect_mul_pow Complex.ofRealHom z (n+1) G hd'
  have he : z⁻¹ * (N.map Complex.ofRealHom).eval z⁻¹ / (z⁻¹)^(n+2) =
      (G.map Complex.ofRealHom).eval z := by
    rw [← hr, inv_pow, div_inv_eq_mul, pow_succ z (n+1)]
    field_simp
  exact ⟨by simp [hn], (congrArg Complex.im he).trans hi, (congrArg Complex.re he).symm ▸ hp⟩

end SchoenbergStarter.Crossing

end
end

/-! ## SchoenbergStarter.BoundaryCrossingNodes -/

section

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

end
end

/-! ## SchoenbergStarter.BoundaryCrossingFamily -/

section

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

end
end

/-! ## SchoenbergStarter.BoundaryCrossingBase -/

section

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

end
end

/-! ## SchoenbergStarter.BoundaryCrossingSharp -/

section

/-! The polynomial construction attains the positive boundary count in every degree. -/
noncomputable section
open Polynomial Filter
open scoped Topology

namespace SchoenbergStarter.Crossing

private theorem family_real_at_nodes (n : ℕ) (t : ℝ) (i : Fin (2*n+1)) :
    ((family (sharpParameters n t)).eval₂ Complex.ofRealHom (sharpNode n t i)).im = 0 := by
  let z := sharpNode n t i
  change ((family _).eval₂ _ z).im = 0
  have hz : ‖z‖ = 1 := circleParam_norm (t * offset n i)
  rw [family_im _ z hz]
  rcases sharpNode_vanishing_factor n t i with h | h
  · exact mul_eq_zero_of_left h _
  · apply mul_eq_zero_of_right
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨z.re, h, by simp⟩

/-- A real-coefficient polynomial with zero constant term sends 2B−3 distinct
unit points to the open positive ray. The parameter is chosen after intersecting
the finitely many neighborhoods on which each real part stays positive. -/
theorem sharp_disk_polynomial (B : ℕ) (hB : 2 ≤ B) :
    ∃ (G : ℝ[X]) (s : Finset ℂ), G ≠ 0 ∧ G.natDegree = B-1 ∧ G.eval 0 = 0 ∧
      s.card = 2*B-3 ∧ ∀ z ∈ s, ‖z‖=1 ∧ ((G.map Complex.ofRealHom).eval z).im=0 ∧
        0<((G.map Complex.ofRealHom).eval z).re := by
  classical
  let n := B-2
  let V (t : ℝ) (i : Fin (2*n+1)) :=
    (family (sharpParameters n t)).eval₂ Complex.ofRealHom (sharpNode n t i)
  have hc (i : Fin (2*n+1)) : Continuous (fun t => (V t i).re) :=
    Complex.continuous_re.comp (family_eval_continuous n (fun j => sharpCoordinate j)
      continuous_sharpCoordinate (fun t => sharpNode n t i) (continuous_sharpNode n i))
  have hinit (i : Fin (2*n+1)) : 0 < (V 0 i).re := by
    dsimp only [V]
    rw [sharpNode_zero, sharpParameters_zero]
    have hx := eval₂_hom (p := family (List.replicate n 1)) Complex.ofRealHom (1:ℝ)
    rw [map_one] at hx
    rw [hx]
    exact family_one_pos n
  have hall : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < (V t i).re :=
    eventually_all.mpr (fun i => continuousAt_const.eventually_lt (hc i).continuousAt (hinit i))
  have hside : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < (V t i).re := hall.filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hpos⟩ := (hpositive.and hside).exists
  have ht' : 0 < t := ht
  let L := sharpParameters n t
  let s := Finset.univ.image (sharpNode n t)
  refine ⟨family L, s, family_ne_zero L, ?_, ?_, ?_, ?_⟩
  · rw [family_natDegree]
    simp only [L, sharpParameters, List.length_ofFn]
    dsimp [n]
    omega
  · simp [family]
  · rw [Finset.card_image_of_injective _ (sharpNode_injective n ht'.ne')]
    simp only [Finset.card_univ, Fintype.card_fin]
    dsimp [n]
    omega
  · intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [eval_map]
    exact ⟨circleParam_norm _, family_real_at_nodes n t i, hpos i⟩

end SchoenbergStarter.Crossing

end
end

/-! ## SchoenbergStarter.BoundaryCrossingCount -/

section

/-! The two assertions of Proposition 5.1 for the actual boundary values of N/P. -/

noncomputable section
open Polynomial

namespace SchoenbergStarter.Crossing

/-- Points on the unit circle whose boundary value belongs to the nonnegative real ray. -/
def nonnegativeCrossings (N P : ℂ[X]) : Set ℂ :=
  {b | ‖b‖ = 1 ∧ (b * N.eval b / P.eval b).im = 0 ∧ 0 ≤ (b * N.eval b / P.eval b).re}

/-- All hypotheses of the upper bound are on the input polynomials. -/
theorem boundary_crossing_bound (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X])
    (hN : N ≠ 0) (hP : P.natDegree = B) (hd : N.natDegree ≤ B-2)
    (hr : ∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) :
    (nonnegativeCrossings N P).Finite ∧ (nonnegativeCrossings N P).ncard ≤ 2*B-3 := by
  obtain ⟨hneg,hother⟩ := rational_boundary_values B hB N P hN hP hd hr
  have hc (z : ℂ) (hu : ‖z‖ = 1) : P.eval z ≠ 0 :=
    fun hz => (hr z hz).ne hu
  exact nonnegative_boundary_set_bound B N P hB hd hP hc hother hneg

/-- The sharp example has real coefficients and a true pole of order B at
zero. Every nonnegative crossing of this example is strictly positive. -/
theorem boundary_crossing_attainment (B : ℕ) (hB : 2 ≤ B) :
    ∃ N : ℝ[X], N.eval 0 ≠ 0 ∧ N.natDegree ≤ B-2 ∧
      let S := nonnegativeCrossings (N.map Complex.ofRealHom) (X^B)
      S.Finite ∧ S.ncard = 2*B-3 ∧ ∀ b ∈ S, 0 < (b * (N.map Complex.ofRealHom).eval b / b^B).re := by
  classical
  obtain ⟨G,s,hG,hdeg,h0,hcards,hvals⟩ := sharp_disk_polynomial B hB
  obtain ⟨N,v,hN0,hNdeg,hcard,hv⟩ :=
    lift_positive_nodes B hB G hG hdeg h0 s hcards hvals
  refine ⟨N, hN0, hNdeg, ?_⟩
  let M := N.map Complex.ofRealHom
  let S := nonnegativeCrossings M (X^B)
  change S.Finite ∧ S.ncard = 2*B-3 ∧ ∀ b ∈ S, 0 < (b * M.eval b / b^B).re
  have hne : N ≠ 0 := fun h => hN0 (by simp [h])
  have hM : M ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hne
  have hd : M.natDegree ≤ B-2 := by
    simpa only [M, natDegree_map_eq_of_injective Complex.ofRealHom.injective] using hNdeg
  have hr (z : ℂ) (hz : (X^B : ℂ[X]).IsRoot z) : ‖z‖ < 1 := by
    have hzpow : z^B = 0 := by simpa [Polynomial.IsRoot] using hz
    have hz0 : z = 0 := by by_contra h; exact (pow_ne_zero B h) hzpow
    simp [hz0]
  obtain ⟨hfin,hub⟩ := boundary_crossing_bound B hB M (X^B) hM (natDegree_X_pow B) hd hr
  change S.ncard ≤ 2*B-3 at hub
  have hsub : v ⊆ hfin.toFinset := by
    intro b hb
    obtain ⟨hn,hi,hp⟩ := hv b hb
    apply hfin.mem_toFinset.mpr
    simpa only [nonnegativeCrossings, Set.mem_setOf_eq, eval_pow, eval_X, M]
      using And.intro hn (And.intro hi hp.le)
  have heq : v = hfin.toFinset := Finset.eq_of_subset_of_card_le hsub (by
    rw [← Set.ncard_eq_toFinset_card _ hfin, hcard]
    exact hub)
  refine ⟨hfin, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin, ← heq, hcard]
  · intro b hb
    exact (hv b (heq ▸ hfin.mem_toFinset.mpr hb)).2.2

/-- Proposition 5.1. The upper bound holds for all admissible complex rational
functions, and every degree has an extremizer with denominator X^B. -/
theorem sharp_boundary_count (B : ℕ) (hB : 2 ≤ B) :
    (∀ N P : ℂ[X], N ≠ 0 → P.natDegree = B → N.natDegree ≤ B-2 →
      (∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) →
      (nonnegativeCrossings N P).Finite ∧ (nonnegativeCrossings N P).ncard ≤ 2*B-3) ∧
    ∃ N : ℝ[X], N.eval 0 ≠ 0 ∧ N.natDegree ≤ B-2 ∧
      let S := nonnegativeCrossings (N.map Complex.ofRealHom) (X^B)
      S.Finite ∧ S.ncard = 2*B-3 ∧ ∀ b ∈ S, 0 < (b * (N.map Complex.ofRealHom).eval b / b^B).re :=
  ⟨boundary_crossing_bound B hB, boundary_crossing_attainment B hB⟩

end SchoenbergStarter.Crossing

end
end

/-! ## audit.CrossingExample -/

section

/-! Three distinct positive boundary crossings from Proposition 5.1 with B=3. -/
open Polynomial Complex
open scoped ComplexConjugate
noncomputable section

namespace SchoenbergStarter.Audit

/-- The two nonreal vertices give the same positive value and count separately. -/
theorem boundary_crossing_three :
    let N : ℂ[X] := C (3/4) * X - C (1/2)
    let P : ℂ[X] := X^3
    let f (b : ℂ) := b * N.eval b / P.eval b
    let u : ℂ := (3 + I * (Real.sqrt 7 : ℂ)) / 4
    f 1 = 1/4 ∧ f (-1) = -(5/4) ∧
      ‖u‖ = 1 ∧ ‖conj u‖ = 1 ∧ u ≠ conj u ∧ u ≠ 1 ∧ conj u ≠ 1 ∧
      f u = 1/2 ∧ f (conj u) = 1/2 := by
  dsimp only
  let u : ℂ := (3 + I * (Real.sqrt 7 : ℂ)) / 4
  have hs : 0 < Real.sqrt 7 := by positivity
  have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hre : u.re = 3/4 := by norm_num [u, Complex.div_re, Complex.normSq_apply]
  have him : u.im = Real.sqrt 7 / 4 := by norm_num [u, Complex.div_im, Complex.normSq_apply]
  have hu : ‖u‖ = 1 := by
    have hsqu : ‖u‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      nlinarith
    nlinarith [norm_nonneg u]
  have hreal : conj u ≠ u := by
    intro he
    have := Complex.conj_eq_iff_im.mp he
    rw [him] at this
    linarith
  have h1 : u ≠ 1 := by
    intro he
    rw [he] at hre
    norm_num at hre
  have h1' : conj u ≠ 1 := fun he => h1 (by simpa using congrArg conj he)
  have heq : u^2 - (3/2:ℂ) * u + 1 = 0 := by
    have hsqc : (Real.sqrt 7 : ℂ)^2 = 7 := by exact_mod_cast hsq
    dsimp only [u]
    linear_combination (I^2 / 16) * hsqc + (7/16 : ℂ) * Complex.I_sq
  have havg (z : ℂ) (hn : ‖z‖=1) (h : z^2 - (3/2:ℂ)*z + 1 = 0) :
      z * (C (3/4) * X - C (1/2) : ℂ[X]).eval z / (X^3 : ℂ[X]).eval z = 1/2 := by
    have hz : z ≠ 0 := fun e => by simp [e] at hn
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_pow]
    field_simp [hz]
    linear_combination -4*h
  have huc : ‖conj u‖=1 := by simpa using hu
  refine ⟨by norm_num, by norm_num, hu, huc, hreal.symm, h1, h1', havg u hu heq, havg _ huc ?_⟩
  change (conj u)^2 - (3/2:ℂ)*conj u + 1 = 0
  simpa only [map_add, map_sub, map_mul, map_pow, map_div₀, map_ofNat, map_one, map_zero] using congrArg conj heq

end SchoenbergStarter.Audit

end
end

/-! ## SchoenbergStarter.ControlFeedback -/

section

/-! Positive scalar feedback for the loop transfer function `G(z) = z N(z)/P(z)`.
The closed-loop transfer has numerator `z N(z)` and denominator `P(z) - g z N(z)`.
The pole predicate requires a nonzero numerator at the location. -/

noncomputable section

open Polynomial Complex
open scoped ComplexConjugate

namespace SchoenbergStarter.Control

/-- A zero of the feedback denominator at which the numerator does not vanish. -/
def poleAtGain (N P : ℂ[X]) (g : ℝ) (b : ℂ) : Prop :=
  (P - C (g : ℂ) * (X * N)).IsRoot b ∧ (X * N).eval b ≠ 0

/-- When the open-loop denominator does not vanish, a positive gain produces a
closed-loop pole precisely at loop transfer value `1/g`. -/
theorem poleAtGain_iff (N P : ℂ[X]) (g : ℝ) (hg : 0 < g) (b : ℂ)
    (hP : P.eval b ≠ 0) :
    poleAtGain N P g b ↔ b * N.eval b / P.eval b = ((g⁻¹ : ℝ) : ℂ) := by
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  simp only [poleAtGain, Polynomial.IsRoot, eval_sub, eval_mul, eval_C, eval_X,
    Complex.ofReal_inv]
  constructor
  · rintro ⟨hz, _⟩
    apply (div_eq_iff hP).2
    rw [sub_eq_zero.mp hz]
    field_simp
  · intro h
    rw [(div_eq_iff hP).1 h]
    constructor
    · field_simp
      simp
    · exact mul_ne_zero (inv_ne_zero hgc) hP

/-- Distinct unit-circle pole locations attained as the positive gain varies. -/
def positiveGainLocations (N P : ℂ[X]) : Set ℂ :=
  {b | ‖b‖ = 1 ∧ ∃ g : ℝ, 0 < g ∧ poleAtGain N P g b}

/-- On the unit circle away from an open-loop pole, the gain exists exactly
on the strictly positive real ray. -/
theorem mem_positiveGainLocations_iff (N P : ℂ[X]) (b : ℂ) (hP : P.eval b ≠ 0) :
    b ∈ positiveGainLocations N P ↔
      ‖b‖ = 1 ∧ (b * N.eval b / P.eval b).im = 0 ∧
        0 < (b * N.eval b / P.eval b).re := by
  constructor
  · rintro ⟨hu, g, hg, hp⟩
    rw [(poleAtGain_iff N P g hg b hP).1 hp]
    exact ⟨hu, Complex.ofReal_im _, inv_pos.mpr hg⟩
  · rintro ⟨hu, hi, hr⟩
    let g := (b * N.eval b / P.eval b).re⁻¹
    have hg : 0 < g := inv_pos.mpr hr
    refine ⟨hu, g, hg, (poleAtGain_iff N P g hg b hP).2 ?_⟩
    simp only [g, inv_inv]
    apply Complex.ext
    · simp
    · simpa using hi


/-- Strict properness of the loop transfer preserves the characteristic degree
under every real gain, so the denominator is always a genuine polynomial. -/
theorem feedback_denominator_degree (B : ℕ) (hB : 2 ≤ B) (N P : ℂ[X])
    (hP : P.natDegree = B) (hN : N.natDegree ≤ B-2) (g : ℝ) :
    (P - C (g : ℂ) * (X*N)).natDegree = B := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, hP]
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt (natDegree_mul_le)
  rw [natDegree_X, hP]
  omega

/-- The sharp gain-dependent boundary count, including a real extremizer for
each degree and the nonvanishing needed to exclude cancelled poles. -/
theorem sharp_positive_feedback_count (B : ℕ) (hB : 2 ≤ B) :
    (∀ N P : ℂ[X], N ≠ 0 → P.natDegree = B → N.natDegree ≤ B-2 →
      (∀ z : ℂ, P.IsRoot z → ‖z‖ < 1) →
      (positiveGainLocations N P).Finite ∧ (positiveGainLocations N P).ncard ≤ 2*B-3) ∧
    ∃ N : ℝ[X], N.eval 0 ≠ 0 ∧ N.natDegree ≤ B-2 ∧
      (positiveGainLocations (N.map Complex.ofRealHom) (X^B)).Finite ∧
      (positiveGainLocations (N.map Complex.ofRealHom) (X^B)).ncard = 2*B-3 := by
  constructor
  · intro N P hN hd hdeg hstable
    obtain ⟨hfin, hbound⟩ := Crossing.boundary_crossing_bound B hB N P hN hd hdeg hstable
    have sub : positiveGainLocations N P ⊆ Crossing.nonnegativeCrossings N P := by
      intro b hb
      have hPb : P.eval b ≠ 0 := fun hz => (hstable b hz).ne hb.1
      obtain ⟨hu, hi, hr⟩ := (mem_positiveGainLocations_iff N P b hPb).1 hb
      exact ⟨hu, hi, hr.le⟩
    exact ⟨hfin.subset sub, (Set.ncard_le_ncard sub hfin).trans hbound⟩
  · obtain ⟨N,hN,hdeg,hfin,hcard,hpos⟩ := Crossing.boundary_crossing_attainment B hB
    let M := N.map Complex.ofRealHom
    have hne (b : ℂ) (hu : ‖b‖ = 1) : (X^B : ℂ[X]).eval b ≠ 0 := by
      have hb : b ≠ 0 := fun h => by simp [h] at hu
      simpa using pow_ne_zero B hb
    have heq : positiveGainLocations M (X^B) = Crossing.nonnegativeCrossings M (X^B) := by
      ext b
      constructor
      · intro hb
        obtain ⟨hu, hi, hr⟩ := (mem_positiveGainLocations_iff M (X^B) b (hne b hb.1)).1 hb
        exact ⟨hu, hi, hr.le⟩
      · intro hb
        apply (mem_positiveGainLocations_iff M (X^B) b (hne b hb.1)).2
        exact ⟨hb.1, hb.2.1, by simpa only [eval_pow, eval_X, M] using hpos b hb⟩
    exact ⟨N, hN, hdeg, heq.symm ▸ hfin, heq.symm ▸ hcard⟩

/-- In the degree-three example, the real unit pole is reached at gain four,
and both distinct nonreal unit poles are reached at gain two. -/
theorem feedback_gains_three :
    let N : ℂ[X] := C (3/4) * X - C (1/2)
    let P : ℂ[X] := X^3
    let u : ℂ := (3 + I * (Real.sqrt 7 : ℂ)) / 4
    poleAtGain N P 4 1 ∧ ‖u‖ = 1 ∧ ‖conj u‖ = 1 ∧
      u ≠ conj u ∧ u ≠ 1 ∧ conj u ≠ 1 ∧
      poleAtGain N P 2 u ∧ poleAtGain N P 2 (conj u) := by
  let N : ℂ[X] := C (3/4) * X - C (1/2)
  let P : ℂ[X] := X^3
  let u : ℂ := (3 + I * (Real.sqrt 7 : ℂ)) / 4
  obtain ⟨h1, _, hu, hv, huv, hu1, hv1, hfu, hfv⟩ := Audit.boundary_crossing_three
  have hP (b : ℂ) (hb : ‖b‖ = 1) : P.eval b ≠ 0 := by
    have h : b ≠ 0 := fun hz => by simp [hz] at hb
    simpa [P] using pow_ne_zero 3 h
  refine ⟨(poleAtGain_iff N P 4 (by norm_num) 1 (hP 1 (by simp))).2 ?_, hu, hv,
    huv, hu1, hv1, (poleAtGain_iff N P 2 (by norm_num) u (hP u hu)).2 ?_,
    (poleAtGain_iff N P 2 (by norm_num) (conj u) (hP _ hv)).2 ?_⟩
  · convert h1 using 1
    norm_num
  · convert hfu using 1
    norm_num
  · convert hfv using 1
    norm_num

end SchoenbergStarter.Control

end
end

/-! ## SchoenbergStarter.ControlRealization -/

section

/-! Transfer functions and the output-nulling feedback for the diagonal realization. -/

open scoped BigOperators Matrix InnerProductSpace
open Polynomial Matrix PolynomialGeometry

noncomputable section
namespace SchoenbergStarter.Control

variable {d : ℕ}

abbrev State (d : ℕ) := EuclideanSpace ℂ (Fin (d+1))

/-- The measured output and one sampling step of the single-input, single-output plant. -/
def output (b : Fin (d+1) → ℂ) (x : State d) : ℂ := inner ℂ (WithLp.toLp 2 b) x

def stateStep (b α : Fin (d+1) → ℂ) (x : State d) (u : ℂ) : State d :=
  toEuclideanLin (diagonal α) x + u • WithLp.toLp 2 b

theorem zero_output_iff (b : Fin (d+1) → ℂ) (x : State d) :
    output b x = 0 ↔ x ∈ sourcePerp b :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.symm

private theorem output_self {b : Fin (d+1) → ℂ} (hb : ∑ i, star (b i) * b i = 1) :
    output b (WithLp.toLp 2 b) = 1 := by
  simpa [output, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm] using hb

/-- There is exactly one input making the next output vanish. -/
theorem zeroing_input_iff (b α : Fin (d+1) → ℂ) (hb : ∑ i, star (b i)*b i = 1)
    (x : State d) (u : ℂ) :
    output b (stateStep b α x u) = 0 ↔ u = -output b (toEuclideanLin (diagonal α) x) := by
  have hu := output_self hb
  unfold output at hu ⊢
  rw [stateStep, inner_add_right, inner_smul_right, hu, mul_one]
  constructor <;> intro h <;> linear_combination h

/-- On the zero-output space the resulting state is the actual orthogonal compression. -/
theorem zero_dynamics_eq_compression (b α : Fin (d+1) → ℂ)
    (hb : ∑ i, star (b i)*b i = 1) (x : sourcePerp b) :
    stateStep b α x.val (-output b (toEuclideanLin (diagonal α) x.val)) =
      (compressionOp b α x).val := by
  let v := toEuclideanLin (diagonal α) x.val
  change v + (-output b v) • WithLp.toLp 2 b = (sourcePerp b).starProjection v
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · apply (zero_output_iff b _).mp
    exact (zeroing_input_iff b α hb x.val _).mpr rfl
  · rw [sub_add_cancel_left, neg_smul, neg_neg]
    apply Submodule.le_orthogonal_orthogonal _
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Away from the poles the resolvent of the diagonal state map is diagonal with
the reciprocal displacements as entries. -/
theorem diagonal_resolvent (α : Fin (d+1) → ℂ) (z : ℂ) (hz : ∀ i, z ≠ α i) :
    (z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α)⁻¹ =
      diagonal (fun i => (z - α i)⁻¹) := by
  have he : z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α =
      diagonal (fun i => z - α i) := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.diagonal, Matrix.smul_apply]
  rw [he]
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply, Matrix.diagonal, sub_ne_zero.mpr (hz _)]

/-- The state-space transfer function equals the finite Cauchy transform, with
the precise positive real weights of the paper. -/
theorem normalized_transfer (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (ht : ∑ i, t i = 1) (z : ℂ) (hz : ∀ i, z ≠ α i) :
    let b := CompressionDet.normalizedSource d t
    output b (toEuclideanLin ((z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α)⁻¹)
      (WithLp.toLp 2 b)) = Source.sourceFunction Finset.univ α (fun i => (t i : ℂ)) z := by
  intro b
  rw [diagonal_resolvent α z hz]
  simp only [output, EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Source.sourceFunction]
  apply Finset.sum_congr rfl
  intro i _
  have hw := CompressionDet.normalizedSource_weight d t hpos i
  have hbi : star (b i) * b i = (t i : ℂ) := by simpa [b,ht] using hw
  change (z - α i)⁻¹ * b i * star (b i) = _
  rw [← hbi]
  ring

/-- With integer multiplicities the same plant has transfer p′/(n p), for the
actual polynomial with arbitrary nonzero leading coefficient and n its degree. -/
theorem polynomial_transfer (α : Fin (d+1) → ℂ) (m : Fin (d+1) → ℕ)
    (hm : ∀ i, 0 < m i) (a : ℂ) (ha : a ≠ 0) (z : ℂ) (hz : ∀ i, z ≠ α i) :
    let p := C a * Source.sourcePolynomial Finset.univ α m
    let b := CompressionDet.normalizedSource d (rootWeight m)
    output b (toEuclideanLin ((z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α)⁻¹)
      (WithLp.toLp 2 b)) = p.derivative.eval z / (p.natDegree * p.eval z) := by
  dsimp only
  rw [normalized_transfer α _ (rootWeight_pos m hm) (sum_rootWeight m hm) z hz,
    source_degree α m a ha, derivative_C_mul, eval_mul, eval_mul, eval_C]
  let P := Source.sourcePolynomial Finset.univ α m
  have hP : P.eval z ≠ 0 := by
    simp only [P,Source.sourcePolynomial, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hz i))
  have hlog := PolynomialRecovery.logarithmic_derivative_of_identity α (fun i => (m i : ℂ)) P
    (PolynomialRecovery.integer_source_polynomial α m hm).2 z hP hz
  have hs : (((∑ i, m i) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty).ne'
  change (∑ i, (rootWeight m i : ℂ) / (z-α i)) = a * P.derivative.eval z / (_ * (a * P.eval z))
  calc
    _ = (∑ i, (m i : ℂ) / (z-α i)) / (((∑ i, m i) : ℕ) : ℂ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [rootWeight, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    _ = _ := by rw [← hlog]; field_simp

/-- Equal residues make the reduced transfer numerator the monic normalization
of the derivative of the simple-pole support polynomial. -/
theorem equal_residue_numerator (α : Fin (d+1) → ℂ) :
    Source.numerator Finset.univ α (fun _ => (d+1 : ℂ)⁻¹) =
      C (d+1 : ℂ)⁻¹ * (Source.support Finset.univ α).derivative := by
  have hk : (d+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hm : Source.mass Finset.univ (fun _ : Fin (d+1) => (d+1 : ℂ)⁻¹) = 1 := by
    simp [Source.mass, nsmul_eq_mul, hk]
  have hd := Source.derivative_sourcePolynomial (𝕜 := ℂ) Finset.univ α (fun _ => 1)
    (by simp)
  simp [Source.sourcePolynomial, Source.inheritedFactor] at hd
  rw [Source.numerator, hm]
  change C (1 : ℂ)⁻¹ * Source.rawNumerator _ _ _ =
    C (d+1 : ℂ)⁻¹ * (∏ i, (X - C (α i))).derivative
  rw [hd]
  simp [Source.rawNumerator, Finset.mul_sum]

/-- For distinct poles of equal mass, all finite transfer zeros coincide at the
specified point precisely when the monic pole polynomial is the translated
regular-polygon binomial. Both sides refer to the original pole coordinates. -/
theorem equal_residue_coalescence_iff {d : ℕ} (hd : 0 < d) (α : Fin (d+1) → ℂ)
    (hα : Function.Injective α) (w : ℂ) :
    (Source.numerator Finset.univ α (fun _ => (d+1 : ℂ)⁻¹)).roots = Multiset.replicate d w ↔
      ∃ B : ℂ, B ≠ 0 ∧ Source.support Finset.univ α = (X-C w)^(d+1) - C B := by
  classical
  let Q := Source.support Finset.univ α
  let N := Source.numerator Finset.univ α (fun _ => (d+1 : ℂ)⁻¹)
  let P : ℂ[X] := (X-C w)^(d+1)
  change N.roots = _ ↔ ∃ B : ℂ, B ≠ 0 ∧ Q = P - C B
  have hk : (d+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hm : Source.mass Finset.univ (fun _ : Fin (d+1) => (d+1 : ℂ)⁻¹) = 1 := by
    simp [Source.mass, nsmul_eq_mul, hk]
  have hn : N.Monic := (Source.numerator_isMonicOfDegree _ α _ (hm.trans_ne one_ne_zero)).monic
  have hN : N = C (d+1 : ℂ)⁻¹ * Q.derivative := equal_residue_numerator α
  have hscale : C (d+1 : ℂ) * N = Q.derivative := by
    rw [hN, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hk, C_1, one_mul]
  have hP : P.derivative = C (d+1 : ℂ) * (X-C w)^d := by simp [P, derivative_pow]
  constructor
  · intro hroots
    have hpow : N = (X-C w)^d := by
      have h := eq_prod_roots_of_monic_of_splits_id hn (IsAlgClosed.splits N)
      rwa [hroots, Multiset.map_replicate, Multiset.prod_replicate] at h
    have hdif : (P-Q).derivative = 0 := by rw [derivative_sub, hP, ← hscale, hpow, sub_self]
    have hconst := eq_C_of_derivative_eq_zero hdif
    let B := (P-Q).coeff 0
    have hQP : Q = P-C B := by
      change Q = P - C ((P-Q).coeff 0)
      rw [← hconst]
      abel
    refine ⟨B, ?_, hQP⟩
    intro hz
    have hsame (i : Fin (d+1)) : α i = w := by
      have hr : Q.eval (α i) = 0 := Source.support_eval_at_source _ _ (Finset.mem_univ i)
      rw [hQP, hz] at hr
      simpa [P, sub_eq_zero] using hr
    have hidx := hα ((hsame 0).trans (hsame (Fin.last d)).symm)
    have := congrArg Fin.val hidx
    simp at this
    omega
  · rintro ⟨B, _, hQ⟩
    have hpow : N = (X-C w)^d := by
      rw [hN, hQ, derivative_sub, derivative_C, sub_zero, hP, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hk, C_1, one_mul]
    rw [hpow, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]

end SchoenbergStarter.Control

end
end

/-! ## SchoenbergStarter.ControlPolynomial -/

section

/-! A realization constructed directly from a polynomial, and the finite-time
evolution of its state under the input that keeps the output zero. -/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open Polynomial Matrix PolynomialGeometry

namespace SchoenbergStarter.Control

/-- Start with the polynomial alone: its distinct roots index the state and their
actual multiplicities determine the input. The realized transfer is its normalized
logarithmic derivative at every nonpole. -/
theorem polynomial_input_realization (p : ℂ[X]) (hd : 0 < p.natDegree) :
    ∃ (d : ℕ) (e : Fin (d+1) ≃ ↥p.roots.toFinset),
      let α := fun i => (e i : ℂ)
      let b := CompressionDet.normalizedSource d (rootWeight (fun i => p.roots.count (e i : ℂ)))
      ∀ z : ℂ, p.eval z ≠ 0 →
        output b (toEuclideanLin ((z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α)⁻¹)
          (WithLp.toLp 2 b)) = p.derivative.eval z / (p.natDegree * p.eval z) := by
  classical
  obtain ⟨d, e, hpos, _, hfac⟩ := exists_root_enumeration p hd
  refine ⟨d, e, ?_⟩
  dsimp only
  intro z hz
  have hp : p ≠ 0 := by intro he; simp [he] at hd
  have hsep (i : Fin (d+1)) : z ≠ (e i : ℂ) := by
    intro he
    apply hz
    rw [he]
    exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e i).property)
  have ht := polynomial_transfer (fun i => (e i : ℂ)) (fun i => p.roots.count (e i : ℂ))
    hpos p.leadingCoeff (leadingCoeff_ne_zero.mpr hp) z hsep
  dsimp only at ht
  rw [← hfac] at ht
  exact ht

/-- The closed state step for the unique input enforcing zero next output. -/
def outputNullingStep {d : ℕ} (b α : Fin (d+1) → ℂ) (x : State d) : State d :=
  stateStep b α x (-output b (toEuclideanLin (diagonal α) x))

/-- All sampled states of an initially output-zero trajectory coincide with the
powers of the compressed diagonal operator, in the original state coordinates. -/
theorem outputNulling_iterate {d : ℕ} (b α : Fin (d+1) → ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (n : ℕ) (x : sourcePerp b) :
    (outputNullingStep b α)^[n] x.val = ((compressionOp b α ^ n) x).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]
    exact zero_dynamics_eq_compression b α hb _

end SchoenbergStarter.Control

end
end

/-! ## SchoenbergStarter.ControlTriangle -/

section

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

end
end

/-! ## SchoenbergStarter.Geometry -/

section

namespace SchoenbergStarter

/-- The points lie on one affine real line in the complex plane. -/
def SourceLine {I : Type*} (α : I → ℂ) : Prop :=
  ∃ a u : ℂ, u ≠ 0 ∧ ∀ i, ∃ r : ℝ, α i = a + (r : ℂ) * u

theorem sourceLine_reindex {I J : Type*} (e : I ≃ J) (α : J → ℂ) :
    SourceLine (fun i => α (e i)) ↔ SourceLine α := by
  constructor
  · rintro ⟨a, u, hu, h⟩
    exact ⟨a, u, hu, fun j => by simpa using h (e.symm j)⟩
  · rintro ⟨a, u, hu, h⟩
    exact ⟨a, u, hu, fun i => h (e i)⟩

end SchoenbergStarter

end

/-! ## SchoenbergStarter.LineGeometry -/

section

open Complex
open scoped ComplexConjugate

namespace SchoenbergStarter

private theorem sourceLine_of_real_ratios {I : Type*} (α : I → ℂ) (a u : ℂ)
    (hu : u ≠ 0) (hr : ∀ i, conj ((α i-a)/u) = (α i-a)/u) : SourceLine α := by
  refine ⟨a, u, hu, fun i => ?_⟩
  obtain ⟨r, h⟩ := Complex.conj_eq_iff_real.mp (hr i)
  exact ⟨r, by rw [← h, div_mul_cancel₀ _ hu]; ring⟩

theorem sourceLine_of_common_phase {I : Type*} [Nonempty I] (α : I → ℂ) (w η : ℂ)
    (hsep : ∀ i, w ≠ α i) (hp : ∀ i, star (α i-w) = η*(α i-w)) : SourceLine α := by
  classical
  let j : I := Classical.choice ‹Nonempty I›
  have hu : α j-w ≠ 0 := sub_ne_zero.mpr (hsep j).symm
  apply sourceLine_of_real_ratios α w (α j-w) hu
  intro i
  rw [map_div₀, div_eq_div_iff ((map_ne_zero _).mpr hu) hu]
  change star (α i-w) * (α j-w) = (α i-w)*star (α j-w)
  rw [hp i, hp j]
  ring

theorem sourceLine_of_small {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (hd : d < 2) : SourceLine α := by
  interval_cases d
  · refine ⟨α 0, 1, one_ne_zero, fun i => ⟨0, ?_⟩⟩
    fin_cases i
    simp
  · refine ⟨α 0, α 1 - α 0, sub_ne_zero.mpr (hα.ne (by decide)), fun i => ?_⟩
    fin_cases i
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

end SchoenbergStarter

end

/-! ## SchoenbergStarter.SimpleSchur -/

section

/-! # A prescribed last Schur entry

A root of the characteristic polynomial makes the range of A − wI proper.
Its orthogonal complement supplies a left eigenvector. Appending its unit
normalization to a Schur basis of the complementary compression puts w last.
No ordering or simplicity assumption is needed to construct this basis. -/

noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open Module Matrix Polynomial PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private theorem exists_unit_left_eigenvector (A : Module.End ℂ V) (w : ℂ)
    (hw : A.charpoly.IsRoot w) :
    ∃ v : V, ‖v‖ = 1 ∧ ∀ x, inner ℂ v (A x) = w * inner ℂ v x := by
  let T := A - w • LinearMap.id
  have hker : LinearMap.ker T ≠ ⊥ := by
    have h := (A.hasEigenvalue_iff_isRoot_charpoly w).mpr hw
    simpa only [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] using h
  have hr : (LinearMap.range T)ᗮ ≠ ⊥ :=
    fun h => hker (LinearMap.ker_eq_bot_iff_range_eq_top.mpr (Submodule.orthogonal_eq_bot_iff.mp h))
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  let v : V := (‖u‖⁻¹ : ℂ) • u
  have hm : v ∈ (LinearMap.range T)ᗮ := (LinearMap.range T)ᗮ.smul_mem _ hu
  refine ⟨v, norm_smul_inv_norm hu0, ?_⟩
  intro x
  have h : inner ℂ v (T x) = 0 :=
    inner_eq_zero_symm.mp (hm (T x) ⟨x,rfl⟩)
  simpa only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_right, inner_smul_right, sub_eq_zero] using h

private theorem append_left_eigenvector {n : ℕ} (A : Module.End ℂ V)
    (hn : finrank ℂ V = n+1) (w : ℂ) (v : V) (hv : ‖v‖ = 1)
    (hleft : ∀ x, inner ℂ v (A x) = w * inner ℂ v x) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id ∧ b (Fin.last n) = v := by
  classical
  let U := schurComplement v
  letI : Fact (finrank ℂ V = n+1) := ⟨hn⟩
  have hdim : finrank ℂ U = n :=
    Submodule.finrank_orthogonal_span_singleton (fun h => by simp [h] at hv)
  obtain ⟨a,ha⟩ := exists_schur_basis (schurComplementOp A v) hdim
  let f : Fin (n+1) → V := Fin.snoc (fun i : Fin n => (a i : V)) v
  have hf : Orthonormal ℂ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp [f, hv, inner_self_eq_norm_sq_to_K]
    · rename_i j
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j).symm, if_false]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (a j).property
    · rename_i i
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, if_false]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (a i).property
    · rename_i i j
      simpa only [f, Fin.snoc_castSucc, Fin.castSucc_inj] using a.inner_eq_ite i j
  let b := OrthonormalBasis.mk hf
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using hn.symm)).ge
  have hb : ⇑b = f := OrthonormalBasis.coe_mk _ _
  refine ⟨b, ?_, by rw [hb]; exact Fin.snoc_last ..⟩
  intro i j hij
  change j < i at hij
  rw [schur_entry, hb]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact (lt_irrefl _ hij).elim
  · rename_i j
    simp only [f, Fin.snoc_last, Fin.snoc_castSucc, hleft,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (a j).property, mul_zero]
  · exact (not_lt_of_ge (Fin.le_last _) hij).elim
  · rename_i i j
    have hh := ha (show j < i from hij)
    rw [schur_entry] at hh
    simpa only [Fin.snoc_castSucc, f, schurComplementOp, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
      Submodule.inner_orthogonalProjection_eq_of_mem_left] using hh

private theorem last_schur_row {d : ℕ} (A : Module.End ℂ V) (hd : finrank ℂ V = d)
    (w : ℂ) (heig : A.charpoly.IsRoot w) :
    ∃ (a : OrthonormalBasis (Fin d) ℂ V) (j : Fin d),
      (LinearMap.toMatrix a.toBasis a.toBasis A).BlockTriangular id ∧
      LinearMap.toMatrix a.toBasis a.toBasis A j j = w ∧
      ∀ k, k ≠ j → LinearMap.toMatrix a.toBasis a.toBasis A j k = 0 := by
  obtain ⟨v,hv,hleft⟩ := exists_unit_left_eigenvector A w heig
  cases d with
  | zero =>
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv
    exact ((Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v,hv0⟩).ne' hd).elim
  | succ n =>
    obtain ⟨a,ha,hlast⟩ := append_left_eigenvector A hd w v hv hleft
    refine ⟨a, Fin.last n, ha, ?_, ?_⟩
    · rw [schur_entry, hlast, hleft, inner_self_eq_norm_sq_to_K, hv]
      simp
    · intro k hk
      rw [schur_entry, hlast, hleft, ← hlast, a.orthonormal.inner_eq_zero hk.symm, mul_zero]

/-- Specialize the finite-dimensional statement to a subspace, where its inner product
and scalar structures are the induced structures. -/
private theorem last_schur_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ E) {d : ℕ} (A : Module.End ℂ S)
    (hd : finrank ℂ S = d) (w : ℂ) (heig : A.charpoly.IsRoot w) :
    ∃ (a : OrthonormalBasis (Fin d) ℂ S) (j : Fin d),
      (LinearMap.toMatrix a.toBasis a.toBasis A).BlockTriangular id ∧
      LinearMap.toMatrix a.toBasis a.toBasis A j j = w ∧
      ∀ k, k ≠ j → LinearMap.toMatrix a.toBasis a.toBasis A j k = 0 :=
  last_schur_row A hd w heig

/-- For any root w of the grouped numerator, choose an upper triangular
compression with w on its last row and every other entry of that row zero. -/
theorem schur_simple_source_columns {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (w : ℂ)
    (hw : w ∈ (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots) :
    ∃ Q : Matrix (Fin (d+1)) (Fin d) ℂ, ∃ j : Fin d,
      Qᴴ * Q = 1 ∧ (∀ k, ∑ i, star (normalizedSource d t i) * Q i k = 0) ∧
      (Qᴴ * diagonal α * Q).BlockTriangular id ∧ (Qᴴ * diagonal α * Q) j j = w ∧
      ∀ k, k ≠ j → (Qᴴ * diagonal α * Q) j k = 0 := by
  classical
  let b := normalizedSource d t
  let A := compressionOp b α
  have hd := sourcePerp_finrank b (normalizedSource_normalized d t hpos)
  let a₀ := (stdOrthonormalBasis ℂ (sourcePerp b)).reindex (finCongr hd)
  have hchar : A.charpoly = Source.numerator Finset.univ α (fun i => (t i : ℂ)) := by
    rw [← A.charpoly_toMatrix a₀.toBasis, compressionOp_toMatrix]
    exact positive_weight_compression_charpoly d α t (basisColumns a₀) hpos
      (basisColumns_gram a₀) (basisColumns_orthogonal a₀)
  have heig : A.charpoly.IsRoot w := hchar.symm ▸ isRoot_of_mem_roots hw
  obtain ⟨a,j,ha,hwdiag,hrow⟩ := last_schur_subspace (E := EuclideanSpace ℂ (Fin (d+1)))
    (sourcePerp b) A hd w heig
  refine ⟨basisColumns a, j, basisColumns_gram a, basisColumns_orthogonal a, ?_, ?_, ?_⟩
  · rwa [← compressionOp_toMatrix]
  · rwa [← compressionOp_toMatrix]
  · rwa [← compressionOp_toMatrix]

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.SimpleEquality -/

section

/-! A simple critical position at equality forces the distinct sources to lie
on a line through that position. The argument first singles out its zero-cost
fiber, then lifts a common eigenvector of a compression and its adjoint. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

/-- In an equality case every unit of energy in a singleton fiber would be
an additional allowance, so every off-diagonal entry of its column vanishes. -/
private theorem equality_singleton_column {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (h : Fin d → ℂ)
    (hl : ∀ i j, α i * Q i j = b i * h j + (Q * H) i j)
    (j : Fin d) (w : ℂ) (hj : H j j = w)
    (hsimple : (Finset.univ.val.map (fun k => H k k)).count w = 1)
    (heq : correction α (Finset.univ.val.map (fun k => H k k)) = ∑ k, residualEnergy H k) :
    ∀ k, k ≠ j → H k j = 0 := by
  classical
  let diagV := fun i => H i i
  let bonus := fun z : ℂ => if z = w then residualEnergy H j else 0
  have hmem : w ∈ Finset.univ.image diagV := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have hset : Finset.univ.filter (fun k => diagV k = w) = {j} := by
    have hc : (Finset.univ.filter (fun k => diagV k = w)).card = 1 :=
      (count_diagonal_fiber diagV w).symm.trans hsimple
    obtain ⟨l, hsingle⟩ := Finset.card_eq_one.mp hc
    have hjmem : j ∈ Finset.univ.filter (fun k => diagV k = w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hsingle] at hjmem
    exact hsingle.trans (by rw [Finset.eq_of_mem_singleton hjmem])
  have hallow := correction_add_allowance_le α diagV (residualEnergy H) bonus (by
    intro z _
    by_cases hz : z = w
    · subst z
      simp [bonus, hset]
    · simpa [bonus,hz,diagV] using nearest_le_fiber_energy α b Q H hQ h hl z)
  have hbonus : (∑ z ∈ Finset.univ.image diagV, bonus z) = residualEnergy H j := by
    simp [bonus,hmem]
  rw [hbonus, show correction α (Finset.univ.val.map diagV) = _ from heq] at hallow
  have hzero : residualEnergy H j = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  intro k hk
  have hentry := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
    hzero k (Finset.mem_univ k)
  have he := Complex.normSq_eq_zero.mp hentry
  simpa [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hk] using he

private theorem lift_diagonal_column {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (hb : ∑ i, star (b i)*b i=1)
    (hQ : Qᴴ * Q = 1) (hbQ : ∀ j,∑ i, star (b i)*Q i j=0)
    (j : Fin d) (w : ℂ)
    (hj : (Qᴴ * diagonal α * Q) j j=w)
    (hcol : ∀ k, k ≠ j → (Qᴴ * diagonal α * Q) k j = 0) :
    ∃ γ : ℂ, ∀ i, (α i-w)*Q i j = b i*γ := by
  obtain ⟨h,hl⟩ := lifted_column α b Q hb hQ hbQ
  refine ⟨h j, fun i => ?_⟩
  have hsingle : (Q * (Qᴴ * diagonal α * Q)) i j = Q i j * w := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j, hj]
    · intro k _ hk
      rw [hcol k hk, mul_zero]
    · simp
  have he := hl i j
  rw [hsingle] at he
  linear_combination he

/-- A reducing coordinate line for a diagonal compression supplies an ambient
equation for each of the two diagonal operators D and D*. -/
private theorem reducing_column_phase {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i)*b i=1) (hbn : ∀ i, b i ≠ 0)
    (hQ : Qᴴ * Q = 1) (hbQ : ∀ j,∑ i,star (b i)*Q i j=0)
    (j : Fin d) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hj : (Qᴴ * diagonal α * Q) j j=w)
    (hr : ∀ k, k ≠ j → (Qᴴ * diagonal α * Q) j k=0)
    (hcol : ∀ k, k ≠ j → (Qᴴ * diagonal α * Q) k j=0) :
    ∃ η : ℂ, ∀ i, star (α i-w)=η*(α i-w) := by
  classical
  have hadj : Qᴴ * diagonal (fun i => star (α i)) * Q = (Qᴴ * diagonal α * Q)ᴴ := by
    simp [Matrix.mul_assoc]
    rfl
  obtain ⟨γ,hγ⟩ := lift_diagonal_column α b Q hb hQ hbQ j w hj hcol
  obtain ⟨δ,hδ⟩ := lift_diagonal_column (fun i => star (α i)) b Q hb hQ hbQ j (star w)
    (by rw [hadj]; simp [hj]) (fun k hk => by rw [hadj]; simp [hr k hk])
  have hg : γ ≠ 0 := by
    intro hz
    have hcol0 (i) : Q i j = 0 := by
      have hi := hγ i
      rw [hz, mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr (hsep i).symm)
    have hnorm := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A j j) hQ
    simp [Matrix.mul_apply, hcol0] at hnorm
  refine ⟨δ/γ, fun i => ?_⟩
  have hq : Q i j ≠ 0 := by
    intro hz
    have hi := hγ i
    rw [hz,mul_zero] at hi
    exact (mul_ne_zero (hbn i) hg) hi.symm
  rw [star_sub, div_mul_eq_mul_div, eq_div_iff hg]
  apply mul_right_cancel₀ hq
  calc
    _ = ((star (α i)-star w) * Q i j) * γ := by ring
    _ = (b i * δ) * γ := by rw [hδ i]
    _ = δ * ((α i-w)*Q i j) := by rw [hγ i]; ring
    _ = _ := by ring


/-- At equality a simple zero of the grouped numerator forces a single
conjugation phase for all source displacements. In geometric terms the
sources lie on one line through that critical position. -/
theorem simple_equality_line {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1)
    (c : ℂ) (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) (w : ℂ)
    (hsep : ∀ i, w ≠ α i)
    (hsimple : (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.count w = 1)
    (heq : correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
        (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
          (fun z => Complex.normSq (z-c))).sum)) :
    ∃ η : ℂ, ∀ i, star (α i-w)=η*(α i-w) := by
  classical
  let b := normalizedSource d t
  have hb : ∑ i, star (b i) * b i = 1 := normalizedSource_normalized d t hpos
  have hbn (i) : b i ≠ 0 := by
    have h : star (b i)*b i = (t i : ℂ) := by
      simpa [b,hs] using normalizedSource_weight d t hpos i
    intro hz
    have ht0 : (t i : ℂ) ≠ 0 := by exact_mod_cast (hpos i).ne'
    exact ht0 (by simpa [hz] using h.symm)
  obtain ⟨Q,j,hQ,hbQ,htri,hj,hrow⟩ :=
    schur_simple_source_columns α t hpos w (Multiset.count_pos.mp (by omega))
  obtain ⟨h,hl⟩ := lifted_column α b Q hb hQ hbQ
  let H := Qᴴ * diagonal α * Q
  have hroots := numerator_roots_diagonal α t hpos Q hQ hbQ htri
  have hsum := sum_residualEnergy α t hpos hs c hc Q hQ hbQ htri
  have hdiag : correction α (Finset.univ.val.map (fun k => H k k)) = ∑ k,residualEnergy H k :=
    (congrArg (correction α) hroots).symm.trans (heq.trans hsum.symm)
  rw [hroots] at hsimple
  exact reducing_column_phase α b Q hb hbn hQ hbQ j w hsep hj hrow
    (equality_singleton_column α b Q H hQ h hl j w hj hsimple hdiag)

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.CircleMoments -/

section

/-! Inverse finite quadrature on the circle using the row and column identities
of a square weighted Vandermonde matrix. -/

open scoped BigOperators Matrix
open Matrix

namespace SchoenbergStarter

private theorem star_mul_unit {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  simp

private theorem star_pow_mul_pow_le {z : ℂ} (hz : ‖z‖ = 1) {a b : ℕ} (h : a ≤ b) :
    star (z^a) * z^b = z^(b-a) := by
  have he : b = a + (b-a) := (Nat.add_sub_of_le h).symm
  conv_lhs => rhs; rw [he, pow_add]
  rw [← mul_assoc, star_pow, ← mul_pow, star_mul_unit hz, one_pow, one_mul]

/-- Vanishing moments through order K−1 of K unit nodes force equal positive
weights and node ratios which are K-th roots of unity. -/
theorem circle_moments_rigidity {K : ℕ} (u : Fin K → ℂ) (t : Fin K → ℝ)
    (ht : ∀ i, 0 < t i) (hsum : ∑ i, t i = 1) (hu : ∀ i, ‖u i‖ = 1)
    (hm : ∀ j : ℕ, 0 < j → j < K → ∑ i, (t i : ℂ) * u i ^ j = 0) :
    (∀ i, t i = 1 / (K : ℝ)) ∧ ∀ i b, (u i / u b)^K = 1 := by
  classical
  let a (i : Fin K) : ℂ := (Real.sqrt (t i) : ℂ)
  let V : Matrix (Fin K) (Fin K) ℂ := fun i j => a i * u i ^ j.val
  have ha (i) : star (a i) = a i := by simp [a]
  have ha2 (i) : a i * a i = (t i : ℂ) := by
    simpa [a, ← Complex.ofReal_mul, ← sq] using congrArg Complex.ofReal (Real.sq_sqrt (ht i).le)
  have ha0 (i) : a i ≠ 0 := by
    have h0 : 0 < Real.sqrt (t i) := Real.sqrt_pos.mpr (ht i)
    change (↑(Real.sqrt (t i)) : ℂ) ≠ 0
    exact_mod_cast h0.ne'
  have hu0 (i) : u i ≠ 0 := by
    intro h
    simpa [h] using hu i
  have hdot (j k : Fin K) (hjk : j.val ≤ k.val) :
      (Vᴴ * V) j k = ∑ i, (t i : ℂ) * u i^(k.val-j.val) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.conjTranspose_apply, V, StarMul.star_mul, ha]
    calc
      _ = (a i * a i) * (star ((u i)^j.val) * (u i)^k.val) := by ring
      _ = _ := by rw [ha2, star_pow_mul_pow_le (hu i) hjk]
  have above (j k : Fin K) (h : j < k) : (Vᴴ * V) j k = 0 := by
    rw [hdot j k h.le]
    exact hm _ (Nat.sub_pos_of_lt h) ((Nat.sub_le _ _).trans_lt k.isLt)
  have gram : Vᴴ * V = 1 := by
    ext j k
    rcases lt_trichotomy j k with h | rfl | h
    · rw [Matrix.one_apply_ne h.ne, above j k h]
    · rw [Matrix.one_apply_eq, hdot j j le_rfl, Nat.sub_self]
      simp only [pow_zero, mul_one, ← Complex.ofReal_sum, hsum, Complex.ofReal_one]
    · have hstar := congrArg star (above k j h)
      have hherm : (Vᴴ * V)ᴴ = Vᴴ * V := by simp
      change (Vᴴ * V)ᴴ j k = star (0 : ℂ) at hstar
      rw [hherm, star_zero] at hstar
      rw [hstar, Matrix.one_apply_ne h.ne']
  have gram' : V * Vᴴ = 1 := Matrix.mul_eq_one_comm.mp gram
  have hrow (i b : Fin K) :
      (V * Vᴴ) i b = (a i * a b) * ∑ j : Fin K, (u i / u b)^j.val := by
    have hb : star (u b) = (u b)⁻¹ := eq_inv_of_mul_eq_one_left (star_mul_unit (hu b))
    rw [Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [V, Matrix.conjTranspose_apply, StarMul.star_mul, ha, star_pow, hb, div_eq_mul_inv, mul_pow]
    ring
  constructor
  · intro i
    have h := congrArg (fun A : Matrix (Fin K) (Fin K) ℂ => A i i) gram'
    change (V * Vᴴ) i i = (1 : Matrix (Fin K) (Fin K) ℂ) i i at h
    simp [hrow, ha2, hu0] at h
    have h' : (t i * K : ℝ) = 1 := by exact_mod_cast h
    have hK : K ≠ 0 := Nat.ne_of_gt ((Nat.zero_le _).trans_lt i.isLt)
    exact (eq_div_iff (Nat.cast_ne_zero.mpr hK)).mpr h'
  · intro i b
    by_cases hib : i = b
    · simp [hib, hu0]
    have h := congrArg (fun A : Matrix (Fin K) (Fin K) ℂ => A i b) gram'
    change (V * Vᴴ) i b = (1 : Matrix (Fin K) (Fin K) ℂ) i b at h
    rw [Matrix.one_apply_ne hib, hrow] at h
    have hsum0 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (ha0 i) (ha0 b))
    have hg := geom_sum_mul (u i / u b) K
    rw [← Fin.sum_univ_eq_sum_range, hsum0, zero_mul] at hg
    exact sub_eq_zero.mp hg.symm

end SchoenbergStarter

end

/-! ## SchoenbergStarter.MultiplePolygon -/

section

/-! Recovering ordinary moments on the unit circle from the single genuine critical position. -/

open scoped BigOperators ComplexConjugate
open Polynomial PolynomialGeometry

noncomputable section

namespace SchoenbergStarter

/-- On a common circle the reciprocals are the conjugate displacements divided
by the squared radius. Thus any equidistant genuine position is the barycentre. -/
theorem equidistant_root_is_barycenter {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hs : ∑ i, t i = 1) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hw : w ∈ (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots)
    (hr : ∀ i, ‖α i - w‖ = ‖α 0 - w‖) :
    w = ∑ i, (t i : ℂ) * α i := by
  classical
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  have hmass : Source.mass Finset.univ (fun i => (t i : ℂ)) ≠ 0 := by
    simp [Source.mass, ← Complex.ofReal_sum,hs]
  have hm : (∑ i, (t i : ℂ) / (w-α i)) = 0 := by
    change w ∈ q.roots at hw
    have hq0 : q ≠ 0 := fun h => by simp [h] at hw
    have hroot : q.IsRoot w := (Polynomial.mem_roots hq0).mp hw
    simpa only [Nat.zero_add,pow_one] using
      (Source.moments_vanish_of_numerator_dvd Finset.univ α (fun i => (t i : ℂ))
        w 1 hmass (fun i _ => hsep i) (by simpa using dvd_iff_isRoot.mpr hroot) 0 (by decide))
  have hrad (i) : Complex.normSq (w-α i) = Complex.normSq (w-α 0) := by
    simp only [Complex.normSq_eq_norm_sq, norm_sub_rev w, hr i]
  have hrec (i) : (t i : ℂ) * conj (w-α i) =
      (Complex.normSq (w-α 0) : ℂ) * ((t i : ℂ)/(w-α i)) := by
    rw [← hrad i, ← Complex.mul_conj]
    field_simp [sub_ne_zero.mpr (hsep i)]
  have hz : (∑ i, (t i : ℂ) * conj (w-α i)) = 0 := by
    simp_rw [hrec]
    rw [← Finset.mul_sum, hm,mul_zero]
  have h := congrArg (fun z : ℂ => conj z) hz
  simp only [map_sum,map_mul,Complex.conj_ofReal,Complex.conj_conj,map_zero,mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_one,
    one_mul] at h
  exact sub_eq_zero.mp h

/-- Translate the centre to zero and divide by the displacement of the zeroth source.
The resulting ordinary moments are conjugates of scaled reciprocal moments. -/
theorem normalized_source_moments {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hs : ∑ i, t i = 1) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hroots : (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      Multiset.replicate d w) (hequidist : ∀ i, ‖α i-w‖ = ‖α 0-w‖) :
    let u := fun i => (w-α i)/(w-α 0)
    (∀ i, ‖u i‖ = 1) ∧
    ∀ j : ℕ, 0 < j → j < d+1 → ∑ i, (t i : ℂ) * u i ^ j = 0 := by
  classical
  let u := fun i => (w-α i)/(w-α 0)
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  have hmass : Source.mass Finset.univ (fun i => (t i : ℂ)) ≠ 0 := by
    simp [Source.mass, ← Complex.ofReal_sum,hs]
  have hnorm (i) : ‖u i‖ = 1 := by
    rw [show u i = (w-α i)/(w-α 0) from rfl, norm_div, norm_sub_rev w,
      norm_sub_rev w, hequidist, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hsep 0).symm))]
  refine ⟨hnorm, ?_⟩
  intro j hj hbound
  have hdiv : (X-C w)^d ∣ q := by
    convert Polynomial.pow_rootMultiplicity_dvd q w using 2
    rw [← Polynomial.count_roots,show q.roots = _ from hroots,Multiset.count_replicate_self]
  have hm := Source.moments_vanish_of_numerator_dvd Finset.univ α (fun i => (t i : ℂ)) w d
    hmass (fun i _ => hsep i) hdiv (j-1) (by omega)
  rw [show j-1+1 = j by omega] at hm
  have hconj (i) : conj (u i) = (w-α 0)/(w-α i) := by
    rw [← Complex.inv_eq_conj (hnorm i)]
    exact inv_div _ _
  have ht : (∑ i, (t i : ℂ) * conj (u i)^j) = 0 := by
    calc
      _ = (w-α 0)^j * ∑ i, (t i : ℂ)/(w-α i)^j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hconj, div_pow]
        ring
      _ = 0 := by rw [hm,mul_zero]
  have h := congrArg (fun v : ℂ => conj v) ht
  simpa only [map_sum,map_mul,map_pow, Complex.conj_ofReal, Complex.conj_conj,map_zero] using h

/-- Equal powers of ratios on the normalized circle give equal powers of translated sources. -/
private theorem displacement_powers {d : ℕ} (α : Fin (d+1) → ℂ) (w : ℂ) (hsep : w ≠ α 0)
    (u : Fin (d+1) → ℂ) (hu : ∀ i, u i = (w-α i)/(w-α 0))
    (hr : ∀ i b, (u i / u b)^(d+1) = 1) :
    ∀ i, (α i-w)^(d+1) = (α 0-w)^(d+1) := by
  have hden : w-α 0 ≠ 0 := sub_ne_zero.mpr hsep
  have hu0 : u 0 = 1 := by rw [hu, div_self hden]
  intro i
  have h := hr i 0
  rw [hu0,div_one,hu,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hden)] at h
  calc
    _ = (-1 : ℂ)^(d+1) * (w-α i)^(d+1) := by
      rw [← mul_pow]; congr 1; ring
    _ = (-1 : ℂ)^(d+1) * (w-α 0)^(d+1) := by rw [h]
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- When all genuine zeros coincide and every source is at the same distance
from that point, the masses agree and the sources have a common translated power. -/
theorem single_position_regular {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hroots : (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      Multiset.replicate d w) (hequidist : ∀ i, ‖α i-w‖ = ‖α 0-w‖) :
    (∀ i, t i = 1 / (d+1 : ℝ)) ∧ ∀ i, (α i-w)^(d+1) = (α 0-w)^(d+1) := by
  let u : Fin (d+1) → ℂ := fun i => (w-α i)/(w-α 0)
  obtain ⟨hun, hm⟩ := normalized_source_moments α t hs w hsep hroots hequidist
  obtain ⟨ht, hp⟩ := circle_moments_rigidity u t hpos hs hun hm
  exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using ht,
    displacement_powers α w (hsep 0) u (fun _ => rfl) hp⟩

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.RadialChain -/

section

/-! The first two generalized eigenvectors arising from a double zero of the genuine numerator. -/

noncomputable section
open scoped Matrix InnerProductSpace BigOperators
open Polynomial Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

variable {d : ℕ}

private theorem perp_of_vanishing (b x : Fin (d+1) → ℂ) (hz : ∑ i, star (b i) * x i = 0) :
    (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (d+1))) ∈ sourcePerp b := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  simpa [EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm] using hz

private theorem projection_source_zero (b : Fin (d+1) → ℂ) :
    (sourcePerp b).orthogonalProjection (WithLp.toLp 2 b) = 0 := by
  apply Subtype.ext
  change (sourcePerp b).starProjection (WithLp.toLp 2 b) = 0
  apply Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _)
  rw [sub_zero]
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _)

/-- Construct the chain with its ambient coordinates. The only spectral input is
divisibility of the actual Cauchy numerator by the square of the chosen linear factor. -/
theorem source_double_chain (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (w : ℂ)
    (hsep : ∀ i, w ≠ α i)
    (hroot : (X - C w)^2 ∣ Source.numerator Finset.univ α (fun i => (t i : ℂ))) :
    let b := normalizedSource d t
    ∃ x₁ x₂ : sourcePerp b,
      x₁ ≠ 0 ∧ compressionOp b α x₁ = w • x₁ ∧
      compressionOp b α x₂ = w • x₂ + x₁ ∧
      (∀ i, x₁.val i = b i / (α i-w)) ∧
      (∀ i, x₂.val i = b i / (α i-w)^2) ∧
      (∑ i, star (b i) * (α i * x₂.val i)) = 0 := by
  classical
  let b := normalizedSource d t
  change ∃ x₁ x₂ : sourcePerp b, _
  have hb : ∀ i, star (b i) * b i = (t i : ℂ) := fun i => by
    simpa [b,hs] using normalizedSource_weight d t hpos i
  have hmass : Source.mass Finset.univ (fun i => (t i : ℂ)) ≠ 0 := by
    simp [Source.mass, ← Complex.ofReal_sum,hs]
  have hm := Source.moments_vanish_of_numerator_dvd Finset.univ α (fun i => (t i : ℂ)) w 2
    hmass (fun i _ => hsep i) hroot
  have m₁ := hm 0 (by decide)
  have m₂ := hm 1 (by decide)
  have sep (i) : α i - w ≠ 0 := sub_ne_zero.mpr (hsep i).symm
  let ξ₁ := fun i => b i / (α i-w)
  let ξ₂ := fun i => b i / (α i-w)^2
  have h₁ : (∑ i, star (b i) * ξ₁ i) = 0 := by
    simp only [ξ₁, ← mul_div_assoc,hb]
    simp only [Nat.zero_add,pow_one] at m₁
    simpa only [← neg_sub (w) (α _), div_neg, Finset.sum_neg_distrib, neg_eq_zero] using m₁
  have h₂ : (∑ i, star (b i) * ξ₂ i) = 0 := by
    simp only [ξ₂, ← mul_div_assoc,hb]
    simpa only [← neg_sub (w) (α _), neg_sq] using m₂
  let x₁ : sourcePerp b := ⟨WithLp.toLp 2 ξ₁,perp_of_vanishing b ξ₁ h₁⟩
  let x₂ : sourcePerp b := ⟨WithLp.toLp 2 ξ₂,perp_of_vanishing b ξ₂ h₂⟩
  have rel₁ (i) : α i * ξ₁ i = w * ξ₁ i + b i := by dsimp [ξ₁]; field_simp [sep i]; ring
  have rel₂ (i) : α i * ξ₂ i = w * ξ₂ i + ξ₁ i := by dsimp [ξ₁,ξ₂]; field_simp [sep i]; ring
  have d₁ : toEuclideanLin (diagonal α) x₁.val = w • x₁.val + WithLp.toLp 2 b := by
    ext i
    simpa [toEuclideanLin_apply, mulVec, dotProduct, diagonal, x₁] using rel₁ i
  have d₂ : toEuclideanLin (diagonal α) x₂.val = w • x₂.val + x₁.val := by
    ext i
    simpa [toEuclideanLin_apply, mulVec, dotProduct, diagonal, x₁,x₂] using rel₂ i
  refine ⟨x₁,x₂,?_,?_,?_,fun _ => rfl,fun _ => rfl,?_⟩
  · intro hx
    have hx0 := congrArg (fun v : sourcePerp b => v.val 0) hx
    change b 0 / (α 0 - w) = 0 at hx0
    have hb0 : b 0 = 0 := (div_eq_zero_iff.mp hx0).resolve_right (sep 0)
    have ht := hb 0
    simp [hb0] at ht
    exact (hpos 0).ne (by exact_mod_cast ht)
  · change (sourcePerp b).orthogonalProjection ((toEuclideanLin (diagonal α)) x₁.val) = _
    rw [d₁,map_add,map_smul, Submodule.orthogonalProjection_mem_subspace_eq_self, projection_source_zero,add_zero]
  · change (sourcePerp b).orthogonalProjection ((toEuclideanLin (diagonal α)) x₂.val) = _
    rw [d₂,map_add,map_smul]
    simp only [Submodule.orthogonalProjection_mem_subspace_eq_self]
  · change (∑ i, star (b i) * (α i * ξ₂ i)) = 0
    simp_rw [rel₂, mul_add]
    simp only [Finset.sum_add_distrib, h₁, add_zero]
    calc
      _ = ∑ i, w * (star (b i) * ξ₂ i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [← Finset.mul_sum,h₂,mul_zero]

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.ChainSchur -/

section

/-! # A Schur basis adapted to a prescribed length-two Jordan chain

Start with the first chain vector. Projecting the second vector onto its
orthogonal complement gives an eigenvector of the compressed operator.
These two choices put the second chain vector entirely in the columns whose
diagonal is the prescribed eigenvalue. -/

noncomputable section
open scoped InnerProductSpace
open Module

namespace SchoenbergStarter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The identity is also valid for the zero vector, a convenient case when projecting. -/
private theorem eigen_schur_support {n : ℕ} (A : Module.End ℂ V) (hn : finrank ℂ V = n)
    (w : ℂ) (x : V) (hAx : A x = w • x) :
    ∃ b : OrthonormalBasis (Fin n) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id ∧
      ∀ j, inner ℂ (b j) (A (b j)) ≠ w → inner ℂ (b j) x = 0 := by
  classical
  by_cases hx : x = 0
  · obtain ⟨b, hb⟩ := exists_schur_basis A hn
    exact ⟨b, hb, fun _ _ => by simp [hx]⟩
  cases n with
  | zero =>
    obtain ⟨b,hb⟩ := exists_schur_basis A hn
    exact ⟨b,hb,fun j => j.elim0⟩
  | succ n =>
    obtain ⟨v, hv, hAv, hspan⟩ := normalized_schur_eigenvector A w x hx hAx
    letI : Fact (finrank ℂ V = n + 1) := ⟨hn⟩
    have hdim : finrank ℂ (schurComplement v) = n :=
      Submodule.finrank_orthogonal_span_singleton (fun h => by simp [h] at hv)
    obtain ⟨a, ha⟩ := exists_schur_basis (schurComplementOp A v) hdim
    obtain ⟨b, hb, hzero, hsucc⟩ := prepend_schur_eigenvector A hn w v hv hAv a ha
    refine ⟨b, hb, ?_⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [hzero, hAv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    · intro _
      rw [hsucc]
      exact inner_eq_zero_symm.mp ((schurComplement v).coe_mem (a i) x hspan)

/-- The generalized eigenvector in a length-two Jordan chain has zero coordinates
outside its own diagonal group in a suitably chosen orthonormal Schur basis. -/
theorem exists_chain_schur_basis {n : ℕ} (A : Module.End ℂ V) (hn : finrank ℂ V = n)
    (w : ℂ) (x₁ x₂ : V) (hx : x₁ ≠ 0) (h₁ : A x₁ = w • x₁)
    (h₂ : A x₂ = w • x₂ + x₁) :
    ∃ b : OrthonormalBasis (Fin n) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id ∧
      ∀ j, inner ℂ (b j) (A (b j)) ≠ w → inner ℂ (b j) x₂ = 0 := by
  classical
  cases n with
  | zero =>
    obtain ⟨b,hb⟩ := exists_schur_basis A hn
    exact ⟨b,hb,fun j => j.elim0⟩
  | succ n =>
    obtain ⟨v, hv, hAv, hxv⟩ := normalized_schur_eigenvector A w x₁ hx h₁
    let U := schurComplement v
    let y := U.orthogonalProjection x₂
    have hdiff : x₂ - (y : V) ∈ ℂ ∙ v := by
      simpa only [U, schurComplement, Submodule.orthogonal_orthogonal] using
        (Submodule.sub_starProjection_mem_orthogonal (K := U) x₂)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hdiff
    have hT : schurComplementOp A v y = w • y := by
      have hd : A (x₂ - (y : V)) = w • (x₂ - (y : V)) := by
        rw [← hk, map_smul, hAv, smul_comm]
      have hc : A (y : V) = w • (y : V) + x₁ := by
        rw [map_sub, h₂, smul_sub] at hd
        calc
          A (y : V) = (w • x₂ + x₁) - (w • x₂ - w • (y : V)) := by rw [← hd]; abel
          _ = w • (y : V) + x₁ := by abel
      change U.orthogonalProjection (A (y : V)) = _
      rw [hc, map_add, map_smul, U.orthogonalProjection_mem_subspace_eq_self,
        Submodule.orthogonalProjection_orthogonal_apply_eq_zero hxv, add_zero]
    letI : Fact (finrank ℂ V = n + 1) := ⟨hn⟩
    have hdim : finrank ℂ U = n :=
      Submodule.finrank_orthogonal_span_singleton (fun h => by simp [h] at hv)
    obtain ⟨a, ha, hs⟩ := eigen_schur_support (schurComplementOp A v) hdim w y hT
    obtain ⟨b, hb, h0, hsucc⟩ := prepend_schur_eigenvector A hn w v hv hAv a ha
    refine ⟨b, hb, ?_⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [h0, hAv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    · rw [hsucc]
      intro hne
      have hne' : inner ℂ (a i) (schurComplementOp A v (a i)) ≠ w := by
        change inner ℂ (a i) (U.orthogonalProjection (A (a i : V))) ≠ w
        rwa [Submodule.inner_orthogonalProjection_eq_of_mem_left]
      exact (Submodule.inner_orthogonalProjection_eq_of_mem_left (a i) x₂).symm.trans (hs i hne')

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.SourceChainSchur -/

section

/-! Transport the distinguished second chain vector into Schur coordinates. -/

open scoped Matrix BigOperators InnerProductSpace
open Matrix Polynomial PolynomialGeometry PolynomialGeometry.CompressionDet
noncomputable section
namespace SchoenbergStarter
variable {d : ℕ}

/-- The coefficients of a vector in the source complement reproduce its original ambient
coordinates by matrix multiplication, even if the chosen basis does not preserve the axes. -/
theorem basisColumns_mul_repr {b : Fin (d+1) → ℂ}
    (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b)) (x : sourcePerp b) (i : Fin (d+1)) :
    (basisColumns v *ᵥ (fun j => v.repr x j)) i = x.val i := by
  let L : sourcePerp b →ₗ[ℂ] ℂ :=
    (PiLp.projₗ 2 (𝕜 := ℂ) (β := fun _ : Fin (d+1) => ℂ) i).comp (sourcePerp b).subtype
  calc
    _ = ∑ j, v.repr x j * L (v j) :=
      Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    _ = L x := by
      have h := congrArg (fun y : sourcePerp b => L y) (v.sum_repr x)
      simpa only [map_sum, map_smul, smul_eq_mul] using h

private theorem x₂_norm_at {b α : Fin (d+1) → ℂ} {t : Fin (d+1) → ℝ}
    (hw : ∀ i, star (b i)*b i = (t i : ℂ)) (w : ℂ) (i : Fin (d+1)) :
    Complex.normSq (b i / (α i-w)^2) = t i / (Complex.normSq (α i-w))^2 := by
  have h : Complex.normSq (b i) = t i := by
    apply Complex.ofReal_injective
    simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def] using hw i
  rw [map_div₀, map_pow, h]

private theorem radial_source_columns_from_basis
    (α b : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ) (w : ℂ)
    (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b)) (x : sourcePerp b)
    (htri : (LinearMap.toMatrix v.toBasis v.toBasis (compressionOp b α)).BlockTriangular id)
    (hoff : ∀ j, inner ℂ (v j) (compressionOp b α (v j)) ≠ w → inner ℂ (v j) x = 0)
    (hcoords : ∀ i, x.val i = b i / (α i-w)^2)
    (hweight : ∀ i, star (b i)*b i = (t i : ℂ))
    (hmom : ∑ i, star (b i)*(α i*x.val i) = 0) :
    ∃ (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (u : Fin d → ℂ),
      Qᴴ*Q = 1 ∧ (∀ j, ∑ i, star (b i)*Q i j = 0) ∧
      (Qᴴ*diagonal α*Q).BlockTriangular id ∧
      (∀ j, (Qᴴ*diagonal α*Q) j j ≠ w → u j = 0) ∧
      (∀ i, (Q *ᵥ u) i = b i / (α i-w)^2) ∧
      (∑ i, star (b i)*(α i*(Q *ᵥ u) i)) = 0 ∧
      (∀ i, Complex.normSq ((Q *ᵥ u) i) = t i / (Complex.normSq (α i-w))^2) := by
  refine ⟨basisColumns v,fun j => v.repr x j,basisColumns_gram v,basisColumns_orthogonal v,
    ?_,?_,?_,?_,?_⟩
  · rwa [← compressionOp_toMatrix v α]
  · intro j hj
    change v.repr x j = 0
    rw [v.repr_apply_apply]
    apply hoff j
    rw [← compressionOp_toMatrix v α, LinearMap.toMatrix_apply, v.coe_toBasis_repr_apply, v.repr_apply_apply] at hj
    exact hj
  · intro i
    exact (basisColumns_mul_repr v x i).trans (hcoords i)
  · simpa only [basisColumns_mul_repr] using hmom
  · intro i
    rw [basisColumns_mul_repr,hcoords]
    exact x₂_norm_at hweight w i

/-- Specialize the adapted Schur theorem to an operator on a subspace with induced geometry. -/
private theorem subspace_chain_schur {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ E) (A : Module.End ℂ S) {d : ℕ}
    (hd : Module.finrank ℂ S = d) (w : ℂ) (x₁ x₂ : S) (hx : x₁ ≠ 0)
    (h₁ : A x₁ = w • x₁) (h₂ : A x₂ = w • x₂ + x₁) :
    ∃ v : OrthonormalBasis (Fin d) ℂ S,
      (LinearMap.toMatrix v.toBasis v.toBasis A).BlockTriangular id ∧
      ∀ j, inner ℂ (v j) (A (v j)) ≠ w → inner ℂ (v j) x₂ = 0 :=
  exists_chain_schur_basis A hd w x₁ x₂ hx h₁ h₂

/-- A repeated numerator root selects a Schur representation whose matching diagonal
columns contain the explicit second chain vector, with its exact radial mass at every source. -/
theorem radial_source_columns (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (w : ℂ)
    (hsep : ∀ i, w ≠ α i)
    (hroot : (X - C w)^2 ∣ Source.numerator Finset.univ α (fun i => (t i : ℂ))) :
    let b := normalizedSource d t
    ∃ (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (u : Fin d → ℂ),
      Qᴴ*Q = 1 ∧ (∀ j, ∑ i, star (b i)*Q i j = 0) ∧
      (Qᴴ*diagonal α*Q).BlockTriangular id ∧
      (∀ j, (Qᴴ*diagonal α*Q) j j ≠ w → u j = 0) ∧
      (∀ i, (Q *ᵥ u) i = b i / (α i-w)^2) ∧
      (∑ i, star (b i)*(α i*(Q *ᵥ u) i)) = 0 ∧
      (∀ i, Complex.normSq ((Q *ᵥ u) i) = t i / (Complex.normSq (α i-w))^2) := by
  let b := normalizedSource d t
  obtain ⟨x₁,x₂,hx,h₁,h₂,_,hcoords,hm⟩ := source_double_chain α t hpos hs w hsep hroot
  have hb := normalizedSource_normalized d t hpos
  obtain ⟨v,htri,hoff⟩ := subspace_chain_schur (E := EuclideanSpace ℂ (Fin (d+1))) (sourcePerp b)
    (compressionOp b α) (sourcePerp_finrank b hb) w x₁ x₂ hx h₁ h₂
  exact radial_source_columns_from_basis α b t w v x₂ htri hoff hcoords
    (fun i => by simpa [b,hs] using normalizedSource_weight d t hpos i) hm

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.RadialColumn -/

section

/-! A unit vector in the kernel of the row removed from a block certifies that
every ambient coordinate retains at least the square of that vector's entry. -/
open scoped BigOperators Matrix ComplexConjugate
open Matrix Complex

namespace SchoenbergStarter

variable {ι J : Type*} [Fintype ι] [Fintype J]

private lemma unit_direction_in_kernel (h v : J → ℂ) (hj : 2 ≤ Fintype.card J)
    (hv : (∑ j, normSq (v j)) = 1) (hker : (∑ j, h j * v j) = 0) :
    ∃ u : J → ℂ, ∃ k : ℂ, energy u = 1 ∧ (∀ j, h j = k * u j) ∧
      (∑ j, u j * v j) = 0 := by
  classical
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hj
  have normalize (r : J → ℂ) (hr : r ≠ 0) (hrv : (∑ j, r j * v j) = 0) :
      ∃ u : J → ℂ, ∃ k : ℂ, energy u = 1 ∧ (∀ j, r j = k * u j) ∧
        (∑ j, u j * v j) = 0 := by
    obtain ⟨u,k,hu,hk⟩ := unit_direction r
    have hk0 : k ≠ 0 := by
      intro hz
      apply hr
      ext j
      simp [hk,hz]
    refine ⟨u,k,hu,hk, ?_⟩
    simp_rw [hk, mul_assoc] at hrv
    rw [← Finset.mul_sum] at hrv
    exact (mul_eq_zero.mp hrv).resolve_left hk0
  by_cases hz : h = 0
  · obtain ⟨p, hp⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hh
      simp [hh] at hv
    obtain ⟨l, hl⟩ := exists_ne p
    let r : J → ℂ := fun j => (if j = l then v p else 0) - (if j = p then v l else 0)
    have hr : r ≠ 0 := by
      intro hh
      have := congrFun hh l
      simp [r,hl,hp] at this
    have hrv : (∑ j, r j * v j) = 0 := by
      simp only [r, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
      simp [mul_comm]
    obtain ⟨u,k,hu,_,huv⟩ := normalize r hr hrv
    exact ⟨u,0,hu,fun j => by simp [hz],huv⟩
  · exact normalize h hz hker

/-- The energy of the row after projecting away u dominates its scalar
coordinate along any unit v annihilated by u. -/
private lemma retain_witness (x u v : J → ℂ) (hu : energy u = 1)
    (hv : (∑ j, normSq (v j)) = 1) (huv : (∑ j, u j * v j) = 0) :
    normSq (∑ j, x j * v j) ≤ energy x - normSq (coefficient x u) := by
  let c := coefficient x u
  let y := fun j => x j - c * u j
  let d := ∑ j, x j * v j
  have he : energy y = energy x - normSq c := by
    simpa [energy, y, c] using remove_one_direction x u hu 1 c
  have hy : coefficient y (fun j => conj (v j)) = d := by
    change (∑ j, (x j - c * u j) * conj (conj (v j))) = d
    simp only [starRingEnd_self_apply, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum, huv, mul_zero, sub_zero, d]
  have hc : energy (fun j => conj (v j)) = 1 := by simpa [energy] using hv
  have hn : 0 ≤ ∑ j, normSq (1 * y j - d * conj (v j)) := Finset.sum_nonneg (fun _ _ => normSq_nonneg _)
  rw [remove_one_direction y _ hc 1 d, hy, he] at hn
  simpa using hn

/-- If a unit vector v lies in the kernel of the row h, the residual group
keeps at least |(Qv)ᵢ|² in every coordinate. The orthogonal source direction b
also gives the upper bound 1−|bᵢ|². -/
theorem block_column_witness_weights [DecidableEq J]
    (Q : Matrix ι J ℂ) (hQ : Qᴴ * Q = 1)
    (a b : ι → ℂ) (h v : J → ℂ) (hcard : 2 ≤ Fintype.card J)
    (hrow : ∀ i, (∑ j, normSq (Q i j)) ≤ 1 - normSq (b i))
    (hv : (∑ j, normSq (v j)) = 1) (hker : (∑ j, h j * v j) = 0) :
    ∃ q : ι → ℝ, (∀ i, normSq ((Q *ᵥ v) i) ≤ q i ∧ q i ≤ 1 - normSq (b i)) ∧
      (∑ i, q i) = (Fintype.card J : ℝ) - 1 ∧
      (∑ i, q i * normSq (a i)) ≤
        ∑ i, ∑ j, normSq (a i * Q i j - b i * h j) := by
  classical
  obtain ⟨u,k,hu,hk,huv⟩ := unit_direction_in_kernel h v hcard hv hker
  let c : ι → ℂ := fun i => coefficient (Q i) u
  let q : ι → ℝ := fun i => energy (Q i) - normSq (c i)
  have hsumc : ∑ i, normSq (c i) = 1 := by
    have hh := column_isometry_normSq Q hQ (fun j => conj (u j))
    simpa only [Matrix.mulVec, dotProduct, Complex.normSq_conj, ← hu, energy,
      c, coefficient] using hh
  refine ⟨q, fun i => ⟨retain_witness (Q i) u v hu hv huv,
    (sub_le_self _ (normSq_nonneg _)).trans (hrow i)⟩, ?_, ?_⟩
  · change ∑ i, (energy (Q i) - normSq (c i)) = _
    rw [Finset.sum_sub_distrib, hsumc]
    congr 1
    unfold energy
    rw [Finset.sum_comm]
    simp [column_norm Q hQ]
  · apply Finset.sum_le_sum
    intro i _
    simp_rw [hk, ← mul_assoc]
    rw [remove_one_direction (Q i) u hu (a i) (b i * k)]
    exact (mul_comm _ _).le.trans (le_add_of_nonneg_right (normSq_nonneg _))

end SchoenbergStarter

end

/-! ## SchoenbergStarter.RadialCoordinates -/

section

/-! The row discarded by the source compression, the capacity left in each
ambient coordinate, and the normalization of a witness supported on a
selected set of Schur columns. -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open Matrix Complex PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

variable {d : ℕ}

/-- Row of coefficients of the source component of the diagonal operator. -/
def sourceRow (α b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (j : Fin d) : ℂ := ∑ i, star (b i) * (α i * Q i j)

/-- The usual column lifting uses precisely the row obtained by pairing with b. -/
theorem lifted_sourceRow (α b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) (i : Fin (d+1)) (j : Fin d) :
    α i * Q i j = b i * sourceRow α b Q j + (Q * (Qᴴ * diagonal α * Q)) i j := by
  let H := Qᴴ * diagonal α * Q
  obtain ⟨h, hl⟩ := lifted_column α b Q hb hQ hbQ
  have hortho : ∑ k, star (b k) * (Q * H) k j = 0 := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hbQ, zero_mul, Finset.sum_const_zero]
  have hr : sourceRow α b Q j = h j := by
    unfold sourceRow
    change ∑ k, star (b k) * (α k * Q k j) = h j
    simp_rw [hl, mul_add]
    rw [Finset.sum_add_distrib, hortho, add_zero]
    simp only [← mul_assoc, ← Finset.sum_mul, hb, one_mul]
  simpa only [hr] using hl i j

/-- The removed component on any linear combination follows by matrix multiplication. -/
theorem sourceRow_mulVec (α b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (v : Fin d → ℂ) :
    ∑ j, sourceRow α b Q j * v j = ∑ i, star (b i) * (α i * (Q *ᵥ v) i) := by
  simp only [sourceRow, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- The part of a row left for the compression is exactly one minus the
squared length of the source entry. -/
theorem source_row_capacity (b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) (i : Fin (d+1)) :
    (∑ j, normSq (Q i j)) + normSq (b i) = 1 := by
  let U := sourceCoordinates d b Q
  have hU : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp (sourceCoordinates_unitary d b Q hb hQ hbQ)
  have he := congrArg (fun T : Matrix (Fin (d+1)) (Fin (d+1)) ℂ => T i i) hU
  change ∑ j, U i j * star (U i j) = _ at he
  rw [Fin.sum_univ_succ] at he
  apply Complex.ofReal_injective
  simpa only [U, sourceCoordinates_zero, sourceCoordinates_succ, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_one,
    Matrix.one_apply_eq, add_comm] using he

section Restrict
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Keep only the selected column indices. -/
def restrictColumns (Q : Matrix I J ℂ) (s : Finset J) : Matrix I s ℂ := fun i j => Q i j.1

omit [Fintype J] in
theorem restrictColumns_gram (Q : Matrix I J ℂ) (hQ : Qᴴ * Q = 1) (s : Finset J) :
    (restrictColumns Q s)ᴴ * restrictColumns Q s = 1 := by
  ext j k
  have hh := congrArg (fun M : Matrix J J ℂ => M j.val k.val) hQ
  simpa [restrictColumns, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using hh

omit [DecidableEq J] in
private theorem sum_on_support {T : Type*} [AddCommMonoid T] (s : Finset J) (f : J → T)
    (hs : ∀ j, j ∉ s → f j = 0) : ∑ j : s, f j.val = ∑ j, f j := by
  rw [Finset.sum_coe_sort]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hs j hj)

omit [Fintype I] [DecidableEq J] in
theorem restrictColumns_mulVec (Q : Matrix I J ℂ) (s : Finset J) (v : J → ℂ)
    (hs : ∀ j, j ∉ s → v j = 0) :
    (restrictColumns Q s) *ᵥ (fun j : s => v j.val) = Q *ᵥ v := by
  funext i
  exact sum_on_support s (fun j => Q i j * v j) (fun j hj => by simp [hs j hj])

end Restrict

/-- A restriction uses at most the row capacity of the whole compression. -/
theorem restrictColumns_row_capacity (b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) (s : Finset (Fin d)) (i : Fin (d+1)) :
    ∑ j, normSq (restrictColumns Q s i j) ≤ 1 - normSq (b i) := by
  change ∑ j : s, normSq (Q i j.val) ≤ _
  rw [Finset.sum_coe_sort s (fun j => normSq (Q i j)), ← source_row_capacity b Q hb hQ hbQ i, add_sub_cancel_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => normSq_nonneg _)

/-- Normalize the coordinates of an ambient source-orthogonal vector after
restricting to the columns supporting it. Orthogonality of the discarded
row to this witness is established by the ambient pairing with the
diagonal image. -/
theorem restricted_radial_witness (α b x : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (hQ : Qᴴ * Q = 1)
    (s : Finset (Fin d)) (v : Fin d → ℂ)
    (hs : ∀ j, j ∉ s → v j = 0) (hx : Q *ᵥ v = x)
    (hz : ∑ i, star (b i) * (α i * x i) = 0) (hpos : 0 < ∑ i, normSq (x i)) :
    ∃ u : s → ℂ, (∑ j, normSq (u j)) = 1 ∧
      (∑ j, sourceRow α b Q j.val * u j) = 0 ∧
      ∀ i, normSq ((restrictColumns Q s *ᵥ u) i) = normSq (x i) / ∑ k, normSq (x k) := by
  let L := Real.sqrt (∑ k, normSq (x k))
  have hLL : L * L = ∑ k, normSq (x k) := Real.mul_self_sqrt hpos.le
  have hsum : ∑ j : s, normSq (v j.val) = ∑ k, normSq (x k) := by
    rw [sum_on_support s (fun j => normSq (v j)) (fun j hj => by simp [hs j hj]),
      ← column_isometry_normSq Q hQ v, hx]
  refine ⟨fun j => v j.val / (L : ℂ), ?_, ?_, ?_⟩
  · simp only [map_div₀, Complex.normSq_ofReal, ← Finset.sum_div, hLL, hsum, div_self hpos.ne']
  · simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [sum_on_support s (fun j => sourceRow α b Q j * v j) (fun j hj => by simp [hs j hj]),
      sourceRow_mulVec, hx, hz, zero_div]
  · intro i
    have hi := congrFun ((restrictColumns_mulVec Q s v hs).trans hx) i
    change ∑ j : s, restrictColumns Q s i j * v j.val = x i at hi
    change normSq (∑ j : s, restrictColumns Q s i j * (v j.val / (L : ℂ))) = _
    simp only [← mul_div_assoc, ← Finset.sum_div, hi, map_div₀, Complex.normSq_ofReal, hLL]

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.RadialNearest -/

section

/-! Quantitative strengthening of the finite nearest-distance principle. -/
noncomputable section
open scoped BigOperators

namespace SchoenbergStarter

variable {I J : Type*} [Fintype I] [Nonempty I]

/-- Smallest value on the nonempty finite source set. -/
def radialMin (s : I → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty s

/-- Largest value on the nonempty finite source set. -/
def radialMax (s : I → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty s

theorem radialMin_le (s : I → ℝ) (i : I) : radialMin s ≤ s i :=
  Finset.inf'_le s (Finset.mem_univ i)

theorem le_radialMax (s : I → ℝ) (i : I) : s i ≤ radialMax s :=
  Finset.le_sup' s (Finset.mem_univ i)

theorem radialMin_attained (s : I → ℝ) : ∃ a, radialMin s = s a := by
  obtain ⟨a, _, h⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty s
  exact ⟨a, h⟩

theorem radialMax_attained (s : I → ℝ) : ∃ a, radialMax s = s a := by
  obtain ⟨a, _, h⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty s
  exact ⟨a, h⟩

theorem radialMin_pos {s : I → ℝ} (h : ∀ i, 0 < s i) : 0 < radialMin s := by
  obtain ⟨a, ha⟩ := radialMin_attained s
  rw [ha]
  exact h a

theorem radialMin_le_radialMax (s : I → ℝ) : radialMin s ≤ radialMax s := by
  obtain ⟨a, ha⟩ := radialMin_attained s
  rw [ha]
  exact le_radialMax s a

/-- The geometric factor expressed in squared radii s. -/
def radialFactor (t s : I → ℝ) : ℝ :=
  radialMin t * (radialMin s / radialMax s)^2 * (radialMax s - radialMin s)

omit [Nonempty I] in
/-- Moving one admissible amount of mass from b to a lowers its weighted
distance sum by exactly the difference of their squared distances times that amount. -/
theorem nearestSum_exchange (k : ℕ) (s q : I → ℝ) (a b : I)
    (ε : ℝ) (hε : 0 ≤ ε) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (hsum : ∑ i, q i = (k : ℝ)) (ha : q a + ε ≤ 1) (hb : ε ≤ q b) :
    Schoenberg.nearestSum k s + ε * (s b - s a) ≤ ∑ i, q i * s i := by
  classical
  by_cases hab : a = b
  · subst b
    simpa using Schoenberg.nearestSum_le_weighted_of_mass k s q hq0 hq1 hsum
  let u (i : I) := q i + (if a = i then ε else 0) - (if b = i then ε else 0)
  have hu0 (i) : 0 ≤ u i := by
    by_cases hi : a = i
    · subst i
      simpa [u, Ne.symm hab] using add_nonneg (hq0 a) hε
    by_cases hi' : b = i
    · subst i
      simpa [u, hab] using sub_nonneg.mpr hb
    simpa [u, hi, hi'] using hq0 i
  have hu1 (i) : u i ≤ 1 := by
    by_cases hi : a = i
    · subst i
      simpa [u, Ne.symm hab] using ha
    by_cases hi' : b = i
    · subst i
      simpa [u, hab] using (sub_le_self (q b) hε).trans (hq1 b)
    simpa [u, hi, hi'] using hq1 i
  have husum : ∑ i, u i = (k : ℝ) := by
    simp [u, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum]
  have henergy : (∑ i, u i * s i) = (∑ i, q i * s i) + ε * s a - ε * s b := by
    simp [u, sub_mul, add_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h := Schoenberg.nearestSum_le_weighted_of_mass k s u hu0 hu1 husum
  rw [henergy] at h
  linarith

/-- Normalizing the squared coordinates of the second chain vector leaves a
fixed positive share at every source. The input radii s are already squared. -/
theorem radial_min_share_le (t s : I → ℝ) (ht : ∀ i, 0 < t i)
    (htsum : ∑ i, t i = 1) (hs : ∀ i, 0 < s i) (i : I) :
    radialMin t * (radialMin s / radialMax s)^2 ≤
      (t i / (s i)^2) / (∑ j, t j / (s j)^2) := by
  have hmin : 0 < radialMin s := radialMin_pos hs
  have hmax : 0 < radialMax s := hmin.trans_le (radialMin_le_radialMax s)
  have hminT : 0 < radialMin t := radialMin_pos ht
  have hden : 0 < ∑ j, t j / (s j)^2 :=
    Finset.sum_pos (fun j _ => div_pos (ht j) (sq_pos_of_pos (hs j))) Finset.univ_nonempty
  have hdenBound : (∑ j, t j / (s j)^2) ≤ 1 / (radialMin s)^2 := by
    rw [← htsum, div_eq_mul_inv, Finset.sum_mul]
    simp only [← div_eq_mul_inv]
    exact Finset.sum_le_sum (fun j _ => div_le_div_of_nonneg_left (ht j).le
      (sq_pos_of_pos hmin) (pow_le_pow_left₀ hmin.le (radialMin_le s j) 2))
  have hentry : radialMin t / (radialMax s)^2 ≤ t i / (s i)^2 := by
    calc
      _ ≤ (t i) / (radialMax s)^2 :=
        div_le_div_of_nonneg_right (radialMin_le t i) (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (ht i).le (sq_pos_of_pos (hs i))
        (pow_le_pow_left₀ (hs i).le (le_radialMax s i) 2)
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ (radialMin t * (radialMin s / radialMax s)^2) * (1 / (radialMin s)^2) :=
      mul_le_mul_of_nonneg_left hdenBound (mul_nonneg hminT.le (sq_nonneg _))
    _ = radialMin t / (radialMax s)^2 := by field_simp
    _ ≤ _ := hentry

/-- The radial improvement of the nearest-distance lower bound for the column weights. -/
theorem nearestSum_add_radialFactor_le (k : ℕ) (t s q : I → ℝ)
    (ht : ∀ i, 0 < t i) (htsum : ∑ i,t i = 1) (hs : ∀ i, 0 < s i)
    (hmass : ∑ i,q i = (k : ℝ))
    (hlo : ∀ i, (t i / (s i)^2) / (∑ j, t j / (s j)^2) ≤ q i)
    (hhi : ∀ i, q i ≤ 1 - t i) :
    Schoenberg.nearestSum k s + radialFactor t s ≤ ∑ i, q i * s i := by
  let ε := radialMin t * (radialMin s / radialMax s)^2
  have hmin := radialMin_pos hs
  have hmax := hmin.trans_le (radialMin_le_radialMax s)
  have htmin := radialMin_pos ht
  have hε : 0 ≤ ε := mul_nonneg htmin.le (sq_nonneg _)
  have hlo' (i : I) : ε ≤ q i := (radial_min_share_le t s ht htsum hs i).trans (hlo i)
  have hratio : radialMin s / radialMax s ≤ 1 :=
    (div_le_one hmax).mpr (radialMin_le_radialMax s)
  have hr0 : 0 ≤ radialMin s / radialMax s := div_nonneg hmin.le hmax.le
  have hεle : ε ≤ radialMin t := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hratio) htmin.le).trans_eq (mul_one _)
  obtain ⟨a, ha⟩ := radialMin_attained s
  obtain ⟨b, hb⟩ := radialMax_attained s
  have h1 i : q i ≤ 1 := (hhi i).trans (sub_le_self _ (ht i).le)
  have ha1 : q a + ε ≤ 1 := by linarith [hhi a, hεle.trans (radialMin_le t a)]
  have he := nearestSum_exchange k s q a b ε hε (fun i => hε.trans (hlo' i)) h1 hmass ha1 (hlo' b)
  simpa only [radialFactor, ← ha, ← hb, ε] using he

theorem radialMin_equiv [Fintype J] [Nonempty J] (e : I ≃ J) (s : J → ℝ) :
    radialMin (fun i => s (e i)) = radialMin s := by
  obtain ⟨a, ha⟩ := radialMin_attained s
  obtain ⟨b, hb⟩ := radialMin_attained (fun i => s (e i))
  apply le_antisymm
  · rw [ha]
    simpa using radialMin_le (fun i => s (e i)) (e.symm a)
  · rw [hb]
    exact radialMin_le s (e b)

theorem radialMax_equiv [Fintype J] [Nonempty J] (e : I ≃ J) (s : J → ℝ) :
    radialMax (fun i => s (e i)) = radialMax s := by
  obtain ⟨a, ha⟩ := radialMax_attained s
  obtain ⟨b, hb⟩ := radialMax_attained (fun i => s (e i))
  apply le_antisymm
  · rw [hb]
    exact le_radialMax s (e b)
  · rw [ha]
    simpa using le_radialMax (fun i => s (e i)) (e.symm a)

theorem radialFactor_equiv [Fintype J] [Nonempty J] (e : I ≃ J) (t s : J → ℝ) :
    radialFactor (fun i => t (e i)) (fun i => s (e i)) = radialFactor t s := by
  simp only [radialFactor, radialMin_equiv, radialMax_equiv]

private theorem radialMin_square (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    radialMin (fun i => s i ^ 2) = (radialMin s)^2 := by
  obtain ⟨a, ha⟩ := radialMin_attained s
  obtain ⟨b, hb⟩ := radialMin_attained (fun i => s i ^ 2)
  apply le_antisymm
  · rw [ha]
    exact radialMin_le (fun i => s i ^ 2) a
  · rw [hb, ha]
    exact pow_le_pow_left₀ (hs a) (ha ▸ radialMin_le s b) 2

private theorem radialMax_square (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    radialMax (fun i => s i ^ 2) = (radialMax s)^2 := by
  obtain ⟨a, ha⟩ := radialMax_attained s
  obtain ⟨b, hb⟩ := radialMax_attained (fun i => s i ^ 2)
  apply le_antisymm
  · rw [hb, ha]
    exact pow_le_pow_left₀ (hs b) (ha ▸ le_radialMax s b) 2
  · rw [ha]
    exact le_radialMax (fun i => s i ^ 2) a

/-- For ordinary (unsquared) distances the coefficient is the fourth power
of the ratio of the nearest and farthest distances. -/
theorem radialFactor_normSq (t : I → ℝ) (α : I → ℂ) (w : ℂ) :
    radialFactor t (fun i => Complex.normSq (α i - w)) =
      radialMin t * (radialMin (fun i => ‖α i - w‖) /
                      radialMax (fun i => ‖α i - w‖))^4 *
        ((radialMax (fun i => ‖α i - w‖))^2 - (radialMin (fun i => ‖α i - w‖))^2) := by
  simp only [radialFactor, Complex.normSq_eq_norm_sq,
    radialMin_square (fun i => ‖α i - w‖) (fun _ => norm_nonneg _),
    radialMax_square (fun i => ‖α i - w‖) (fun _ => norm_nonneg _), ← div_pow]
  ring

theorem radialFactor_pos (t s : I → ℝ) (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 < s i)
    (hspread : radialMin s < radialMax s) : 0 < radialFactor t s :=
  mul_pos (mul_pos (radialMin_pos ht) (sq_pos_of_pos
    (div_pos (radialMin_pos hs) ((radialMin_pos hs).trans hspread)))) (sub_pos.mpr hspread)

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.RadialFiber -/

section

/-! The quantitative contribution of the Schur columns supporting the second chain vector. -/
noncomputable section
open scoped BigOperators Matrix
open Matrix Complex

namespace SchoenbergStarter

/-- Once the second reciprocal vector belongs to a given group of columns, the
group pays the nearest-distance correction plus the explicit radial factor. -/
theorem radial_fiber_bound {d : ℕ} (α b : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (w : ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (s : Finset (Fin d)) (y : Fin d → ℂ)
    (hc : 2 ≤ s.card) (ht : ∀ i, 0 < t i) (hsum : ∑ i, t i = 1)
    (hb : ∑ i, star (b i) * b i = 1) (hw : ∀ i, normSq (b i) = t i)
    (hQ : Qᴴ * Q = 1) (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (hsep : ∀ i, w ≠ α i) (hsupp : ∀ j, j ∉ s → y j = 0)
    (hker : ∑ i, star (b i) * (α i * (Q *ᵥ y) i) = 0)
    (hx : ∀ i, normSq ((Q *ᵥ y) i) = t i / (normSq (α i - w))^2) :
    Schoenberg.nearestSum (s.card - 1) (fun i => normSq (α i - w)) +
      radialFactor t (fun i => normSq (α i - w)) ≤
      ∑ j ∈ s, ∑ i, normSq ((α i - w) * Q i j - b i * sourceRow α b Q j) := by
  classical
  let dist := fun i => normSq (α i - w)
  have hd (i) : 0 < dist i := normSq_pos.mpr (sub_ne_zero.mpr (hsep i).symm)
  have hpos : 0 < ∑ i, normSq ((Q *ᵥ y) i) :=
    Finset.sum_pos (fun i _ => by
      rw [hx]; exact div_pos (ht i) (sq_pos_of_pos (hd i))) Finset.univ_nonempty
  obtain ⟨v,hv,hker',hcoord⟩ := restricted_radial_witness α b _ Q hQ s y hsupp rfl hker hpos
  have hc' : 2 ≤ Fintype.card s := by simpa using hc
  obtain ⟨q,hq,hm,he⟩ := block_column_witness_weights (restrictColumns Q s)
    (restrictColumns_gram Q hQ s) (fun i => α i - w) b (fun j => sourceRow α b Q j.val)
    v hc' (restrictColumns_row_capacity b Q hb hQ hbQ s) hv hker'
  have hmass : ∑ i, q i = ((s.card - 1 : ℕ) : ℝ) := by
    rw [hm, Fintype.card_coe, Nat.cast_sub (by omega : 1 ≤ s.card)]
    simp
  have hlo (i) : (t i / (dist i)^2) / (∑ j, t j / (dist j)^2) ≤ q i := by
    have hh := (hq i).1
    rw [hcoord i] at hh
    simpa only [hx, dist] using hh
  have hhi (i) : q i ≤ 1 - t i := by simpa only [hw] using (hq i).2
  have hbound := (nearestSum_add_radialFactor_le (s.card - 1) t dist q ht hsum hd
    hmass hlo hhi).trans he
  rw [Finset.sum_comm] at hbound
  rw [← Finset.sum_coe_sort s (fun j => ∑ i, normSq ((α i - w) * Q i j - b i * sourceRow α b Q j))]
  exact hbound

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.RadialGrouped -/

section

/-! A single repeated zero strengthens its own column group. Other groups
still contribute their full distance corrections. -/

open scoped BigOperators Matrix
open Polynomial Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

/-- Lower bound for the residual at a zero of multiplicity at least two of the
actual normalized numerator, away from the sources. -/
theorem grouped_radial_gap {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ) * (α i-c) = 0) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hm : 2 ≤ (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.count w) :
    correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots +
        radialFactor t (fun i => Complex.normSq (α i-w)) ≤
      (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
        (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
          (fun z => Complex.normSq (z-c))).sum) := by
  classical
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  change 2 ≤ q.roots.count w at hm
  have hq0 : q ≠ 0 := by
    rintro h
    simp [h] at hm
  have hdvd : (X-C w)^2 ∣ q :=
    (Polynomial.le_rootMultiplicity_iff hq0).mp (by simpa only [Polynomial.count_roots] using hm)
  let b := normalizedSource d t
  obtain ⟨Q, y, hQ, hbQ, htri, hsupp, _, hker, hx⟩ :=
    radial_source_columns α t hpos hs w hsep hdvd
  let H := Qᴴ * diagonal α * Q
  let L := fun j => H j j
  let s := Finset.univ.filter (fun j => L j = w)
  let δ := radialFactor t (fun i => Complex.normSq (α i-w))
  have hroots : q.roots = Finset.univ.val.map L := numerator_roots_diagonal α t hpos Q hQ hbQ htri
  have hsize : 2 ≤ s.card := by
    rwa [hroots, count_diagonal_fiber] at hm
  have hwmem : w ∈ Finset.univ.image L := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
  have hb := normalizedSource_normalized d t hpos
  have hweight (i) : Complex.normSq (b i) = t i := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self]
    simpa [b, hs, Complex.star_def] using normalizedSource_weight d t hpos i
  have hl := lifted_sourceRow α b Q hb hQ hbQ
  have hstrong := radial_fiber_bound α b t w Q s y hsize hpos hs hb hweight hQ hbQ hsep
    (fun j hj => hsupp j (fun hjw => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjw⟩))) hker hx
  have hbudget := correction_add_allowance_le α L (residualEnergy H)
    (fun z => if z = w then δ else 0) (by
      intro z _
      by_cases hz : z = w
      · subst z
        simpa only [if_pos rfl] using
          hstrong.trans_eq (fiber_ambient_eq α b Q H hQ (sourceRow α b Q) hl w)
      · simpa only [if_neg hz, add_zero] using
          nearest_le_fiber_energy α b Q H hQ (sourceRow α b Q) hl z)
  change correction α q.roots + δ ≤ _
  rw [← sum_residualEnergy α t hpos hs c hc Q hQ hbQ htri, hroots]
  simpa [hwmem] using hbudget

end SchoenbergStarter

end

/-! ## SchoenbergStarter.GroupedNecessity -/

section

/-! Necessity of the geometric alternatives for arbitrary positive normalized masses. -/
open scoped BigOperators
open Polynomial PolynomialGeometry

namespace SchoenbergStarter

noncomputable def groupedDeficit {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ) (c : ℂ) : ℝ :=
  (∑ i, (1-2*t i)*Complex.normSq (α i - c)) -
    (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
      (fun z => Complex.normSq (z-c))).sum)

/-- Zero residual at a repeated numerator root forces all the source radii to coincide. -/
theorem grouped_radii_equal {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (ht : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ)*(α i-c) = 0) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hr : 2 ≤ (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.count w)
    (heq : correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      groupedDeficit α t c) : ∀ i, ‖α i-w‖ = ‖α 0-w‖ := by
  let s := fun i => Complex.normSq (α i-w)
  have h := grouped_radial_gap α t ht hs c hc w hsep hr
  change _ + radialFactor t s ≤ groupedDeficit α t c at h
  rw [heq] at h
  have hbounds : radialMax s ≤ radialMin s := by
    by_contra! hlt
    have hpos := radialFactor_pos t s ht (fun i => Complex.normSq_pos.mpr (sub_ne_zero.mpr (hsep i).symm)) hlt
    linarith
  intro i
  have hz : s i = s 0 := le_antisymm
    ((le_radialMax s i).trans (hbounds.trans (radialMin_le s 0)))
    ((le_radialMax s 0).trans (hbounds.trans (radialMin_le s i)))
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [Complex.sq_norm] using hz

/-- A simple genuine position forces a line. Otherwise every position has
order at least two and hence equals the single weighted barycentre. -/
theorem grouped_equality_necessity {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (t : Fin (d+1) → ℝ) (ht : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ)*(α i-c) = 0)
    (heq : correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      groupedDeficit α t c) :
    SourceLine α ∨ ∃ w B : ℂ, 3 ≤ d+1 ∧ B ≠ 0 ∧ (∀ i, t i = 1/(d+1 : ℝ)) ∧
      ∀ i, (α i-w)^(d+1) = B := by
  classical
  by_cases hsmall : d < 2
  · exact Or.inl (sourceLine_of_small α hα hsmall)
  have hd : 2 ≤ d := by omega
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  have hmass : Source.mass Finset.univ (fun i => (t i : ℂ)) ≠ 0 := by
    simp [Source.mass, ← Complex.ofReal_sum, hs]
  have hseparate (w : ℂ) (hw : w ∈ q.roots) (i) : w ≠ α i := by
    rintro rfl
    exact (Source.numerator_ne_zero_at_source _ _ _ hα.injOn hmass (Finset.mem_univ i)
      (by exact_mod_cast (ht i).ne')) (isRoot_of_mem_roots hw)
  by_cases hsimple : ∃ w, q.roots.count w = 1
  · obtain ⟨w, hw⟩ := hsimple
    have hsep := hseparate w (Multiset.count_pos.mp (by omega))
    obtain ⟨η, hphase⟩ := simple_equality_line α t ht hs c hc w hsep hw heq
    exact Or.inl (sourceLine_of_common_phase α w η hsep hphase)
  have hcard : q.roots.card = d := by
    rw [card_roots_complex]
    simpa [q] using (Source.numerator_isMonicOfDegree Finset.univ α (fun i => (t i : ℂ)) hmass).natDegree_eq
  have hex : q.roots ≠ 0 := fun h => by simp [h] at hcard; omega
  obtain ⟨w, hw⟩ := Multiset.exists_mem_of_ne_zero hex
  have hrad (v : ℂ) (hv : v ∈ q.roots) : ∀ i, ‖α i-v‖ = ‖α 0-v‖ := by
    have hpos := (Multiset.count_pos.mpr hv)
    have hnot : q.roots.count v ≠ 1 := fun h => hsimple ⟨v,h⟩
    exact grouped_radii_equal α t ht hs c hc v (hseparate v hv) (by change 2 ≤ q.roots.count v; omega) heq
  have hcentre (v : ℂ) (hv : v ∈ q.roots) : v = ∑ i,(t i : ℂ)*α i :=
    equidistant_root_is_barycenter α t hs v (hseparate v hv) hv (hrad v hv)
  have hall : q.roots = Multiset.replicate d w := Multiset.eq_replicate.mpr
    ⟨hcard, fun v hv => (hcentre v hv).trans (hcentre w hw).symm⟩
  obtain ⟨hm, hp⟩ := single_position_regular α t ht hs w (hseparate w hw) hall (hrad w hw)
  exact Or.inr ⟨w, (α 0-w)^(d+1), by omega, pow_ne_zero _ (sub_ne_zero.mpr (hseparate w hw 0).symm), hm, hp⟩

end SchoenbergStarter

end

/-! ## SchoenbergStarter.CollinearConverse -/

section

/-! In Schur coordinates a diagonal operator with sources on a real affine
line compresses to a scalar plus a multiple of a Hermitian matrix.  Once
triangular, it is therefore diagonal and has zero Frobenius deficit. -/

noncomputable section
open scoped BigOperators Matrix
open Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

/-- The nearest-distance correction is a sum of nonnegative terms. -/
theorem correction_nonneg {I : Type*} [Fintype I] (α : I → ℂ) (r : Multiset ℂ) :
    0 ≤ correction α r := by
  classical
  apply Finset.sum_nonneg
  intro w _
  dsimp only [Schoenberg.nearestSum]
  split
  · apply Finset.le_inf'
    exact fun s _ => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  · exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

/-- For line-supported sources an upper triangular compression is already
diagonal in the same orthonormal coordinates. -/
theorem sourceLine_schur_diagonal {d : ℕ} (α : Fin (d+1) → ℂ) (hline : SourceLine α)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (hQ : Qᴴ * Q = 1)
    (htri : (Qᴴ * diagonal α * Q).BlockTriangular id) :
    Qᴴ * diagonal α * Q = diagonal (fun j => (Qᴴ * diagonal α * Q) j j) := by
  classical
  obtain ⟨a,u,hu,hr⟩ := hline
  choose r hr using hr
  let R := Qᴴ * diagonal (fun i => (r i : ℂ)) * Q
  have hHerm : Rᴴ = R := by
    have hD : (diagonal (fun i => (r i : ℂ)))ᴴ = diagonal (fun i => (r i : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      exact Complex.conj_ofReal _
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD,
      Matrix.mul_assoc]
  have hdecomp : diagonal α =
      a • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) + u • diagonal (fun i => (r i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hr, mul_comm]
    · simp [hij]
  have hH : Qᴴ * diagonal α * Q = a • (1 : Matrix (Fin d) (Fin d) ℂ) + u • R := by
    rw [hdecomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hQ, Matrix.mul_smul, Matrix.smul_mul]
  have hentry (i j : Fin d) (hij : i ≠ j) :
      (Qᴴ * diagonal α * Q) i j = u * R i j := by
    rw [hH]
    simp [hij]
  have hlower (i j : Fin d) (hij : j < i) : R i j = 0 := by
    exact (mul_eq_zero.mp ((hentry i j (ne_of_gt hij)).symm.trans (htri hij))).resolve_left hu
  ext i j
  by_cases hij : i = j
  · subst j
    exact (Matrix.diagonal_apply_eq _ _).symm
  · rw [Matrix.diagonal_apply_ne _ hij, hentry i j hij]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hHerm
      change star (R j i) = R i j at hh
      rw [← hh, hlower j i hlt, star_zero, mul_zero]
    · rw [hlower i j hgt, mul_zero]

/-- Both the classical deficit and the correction vanish on a real affine
line.  No simplicity or multiplicity assertion about critical roots is
assumed. -/
theorem sourceLine_grouped_zero {d : ℕ} (α : Fin (d+1) → ℂ)
    (t : Fin (d+1) → ℝ) (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1)
    (c : ℂ) (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) (hline : SourceLine α) :
    let roots := (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots
    (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
      (roots.map (fun w => Complex.normSq (w-c))).sum = 0 ∧ correction α roots = 0 := by
  classical
  intro roots
  let b := normalizedSource d t
  have hb : ∑ i, star (b i) * b i = 1 := normalizedSource_normalized d t hpos
  obtain ⟨Q, hQ, hbQ, htri⟩ := schur_source_columns b α hb
  have hdiag := sourceLine_schur_diagonal α hline Q hQ htri
  have hzero : (Qᴴ * diagonal α * Q) - diagonal (fun j => (Qᴴ * diagonal α * Q) j j) = 0 :=
    sub_eq_zero.mpr hdiag
  have hD := (sum_residualEnergy α t hpos hs c hc Q hQ hbQ htri).symm
  simp only [residualEnergy, hzero, Matrix.zero_apply, map_zero, Finset.sum_const_zero] at hD
  refine ⟨hD, le_antisymm ?_ (correction_nonneg α roots)⟩
  exact (grouped_corrected_inequality α t hpos hs c hc).trans_eq hD

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.RegularGroupedConverse -/

section

/-! The grouped equality for any finite equally weighted regular polygon is
the polynomial equality for its simple-root polynomial, expressed in the
grouped coordinates. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry
namespace SchoenbergStarter

/-- Give every location one simple root.  The correction and the deficit
then agree separately with the two quantities of the grouped model. -/
theorem simple_source_transfers {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (t : Fin (d+1) → ℝ) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ) * (α i - c) = 0)
    (ht : ∀ i, t i = 1 / (d+1 : ℝ)) :
    let p := ∏ i, (X - C (α i))
    let roots := (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots
    polynomialCorrection p = correction α roots ∧
      polynomialDeficit p = (∑ i, (1 - 2*t i)*Complex.normSq (α i-c)) -
        (roots.map (fun w => Complex.normSq (w-c))).sum := by
  classical
  intro p roots
  let m : Fin (d+1) → ℕ := fun _ => 1
  have hm (i) : 0 < m i := Nat.zero_lt_one
  have hp : C 1 * Source.sourcePolynomial Finset.univ α m = p := by
    simp [Source.sourcePolynomial, m, p]
  have hweights : rootWeight m = t := by
    funext i
    rw [ht]
    simp [rootWeight, m]
  have hcentroid : rootCentroid p = c := by
    have ha := source_centroid α m 1 one_ne_zero
    rw [hp, hweights] at ha
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul] at hc
    exact ha.trans (sub_eq_zero.mp hc)
  have hpoly0 : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _)
  have hmem (z : ℂ) : z ∈ p.roots.toFinset ↔ ∃ i, α i = z := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def]
    simp [p, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]
    exact exists_congr (fun _ => eq_comm)
  let f (i : Fin (d+1)) : ↥p.roots.toFinset := ⟨α i, (hmem _).mpr ⟨i,rfl⟩⟩
  let e : Fin (d+1) ≃ ↥p.roots.toFinset := Equiv.ofBijective f
    ⟨fun _ _ h => hα (congrArg Subtype.val h), fun z => by
      obtain ⟨i, hi⟩ := (hmem _).mp z.property
      exact ⟨i, Subtype.ext hi⟩⟩
  have hg := genuine_derivative_roots_eq α hα m hm 1 one_ne_zero
  dsimp only at hg
  rw [hp, hweights] at hg
  have hcorr : polynomialCorrection p = correction α roots := by
    unfold polynomialCorrection
    rw [← correction_equiv e (fun z : ↥p.roots.toFinset => (z : ℂ))]
    exact congrArg (correction α) hg
  refine ⟨hcorr, ?_⟩
  have hD := polynomial_deficit_eq α m hm 1 one_ne_zero c
  have hV := source_variance α m 1 one_ne_zero
  dsimp only at hD hV
  rw [hp, hweights] at hD hV
  unfold polynomialDeficit
  rw [hcentroid] at hV ⊢
  rw [hV]
  exact hD


/-- Equal masses on a regular K-gon attain the complete corrected inequality
for positive real sources. Sending each vertex to a simple polynomial root
preserves the weighted deficit and its multiplicity correction. -/
theorem regular_grouped_equality {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (t : Fin (d+1) → ℝ) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) (hK : 3 ≤ d+1) (w B : ℂ)
    (hB : B ≠ 0) (hp : ∀ i, (α i - w)^(d+1) = B) (ht : ∀ i, t i = 1 / (d+1 : ℝ)) :
    let roots := (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots
    correction α roots = (∑ i, (1 - 2*t i)*Complex.normSq (α i-c)) -
        (roots.map (fun w => Complex.normSq (w-c))).sum := by
  obtain ⟨hE,hD⟩ := simple_source_transfers α hα t hs c hc ht
  rw [polygon_product_of_common_power α hα w B (by omega) hp] at hE hD
  have hpoly := polygon_polynomial_equality (d+1) 1 hK Nat.zero_lt_one w B 1 hB one_ne_zero
  simp only [map_one, pow_one, one_mul] at hpoly
  exact hE.symm.trans (hpoly.symm.trans hD)

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.GroupedEquality -/

section

/-! Equality in the corrected inequality for arbitrary positive source weights. -/
open scoped BigOperators
open PolynomialGeometry

namespace SchoenbergStarter

/-- Exact classification for distinct positions and normalized positive real weights. -/
theorem grouped_equality_iff {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (t : Fin (d+1) → ℝ) (ht : ∀ i, 0 < t i) (hs : ∑ i, t i = 1)
    (c : ℂ) (hc : ∑ i, (t i : ℂ)*(α i-c) = 0) :
    correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots = groupedDeficit α t c ↔
      SourceLine α ∨ ∃ w B : ℂ, 3 ≤ d+1 ∧ B ≠ 0 ∧ (∀ i, t i = 1/(d+1 : ℝ)) ∧
        ∀ i, (α i-w)^(d+1) = B := by
  constructor
  · exact grouped_equality_necessity α hα t ht hs c hc
  · rintro (hline | ⟨w, B, hK, hB, hm, hp⟩)
    · have hz := sourceLine_grouped_zero α t ht hs c hc hline
      exact hz.2.trans hz.1.symm
    · exact regular_grouped_equality α hα t hs c hc hK w B hB hp hm

end SchoenbergStarter

end

/-! ## SchoenbergStarter.PolynomialClassification -/

section

/-! # Equality in the polynomial inequality

The theorem takes an arbitrary complex polynomial. Its spectrum and root
multiplicities are recovered internally, including a possible leading scalar.
Equal normalized masses imply equal integer multiplicities, which turn the
regular-polygon root product into a positive power of a translated binomial. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry

namespace SchoenbergStarter

/-- Equal relative root masses give the same integer multiplicity. -/
private theorem rootWeight_injective_values {I : Type*} [Fintype I] [Nonempty I]
    (m : I → ℕ) (hm : ∀ i, 0 < m i) (i j : I) (h : rootWeight m i = rootWeight m j) :
    m i = m j := by
  have hsum : (∑ z, m z) ≠ 0 := (Finset.sum_pos (fun z _ => hm z) Finset.univ_nonempty).ne'
  have hs : (((∑ z, m z) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hsum
  change (m i : ℝ)/((∑ z, m z : ℕ) : ℝ) = (m j : ℝ)/((∑ z, m z : ℕ) : ℝ) at h
  exact_mod_cast (div_left_inj' hs).mp h

/-- Full polynomial equality classification for the multiplicity-corrected
Schoenberg inequality. Collinear support permits arbitrary multiplicities.
In the noncollinear case the roots form a regular polygon and all have the
same multiplicity. -/
theorem polynomial_equality_iff (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    polynomialDeficit p = polynomialCorrection p ↔
      SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ)) ∨
      ∃ (K m : ℕ) (w A B : ℂ), 3 ≤ K ∧ 0 < m ∧ A ≠ 0 ∧ B ≠ 0 ∧
        p = C A * ((X-C w)^K-C B)^m := by
  classical
  obtain ⟨d,e,hm,_,hp⟩ := exists_root_enumeration p (by omega)
  let α : Fin (d+1) → ℂ := fun i => e i
  let m : Fin (d+1) → ℕ := fun i => p.roots.count (α i)
  let t := rootWeight m
  let c := rootCentroid p
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  change ∀ i, 0 < m i at hm
  change p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ α m at hp
  have hα : Function.Injective α := Subtype.val_injective.comp e.injective
  have hp0 : p ≠ 0 := fun h => by simp [h] at hn
  have ha := leadingCoeff_ne_zero.mpr hp0
  have hs : ∑ i, t i = 1 := sum_rootWeight m hm
  have hc : c = ∑ i, (t i : ℂ) * α i :=
    (congrArg rootCentroid hp).trans (source_centroid α m p.leadingCoeff ha)
  have hc0 : ∑ i, (t i : ℂ) * (α i-c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul, hc, sub_self]
  have hg := genuine_derivative_roots_eq α hα m hm p.leadingCoeff ha
  have hΔ := polynomial_deficit_eq α m hm p.leadingCoeff ha c
  have hv := source_variance α m p.leadingCoeff ha
  dsimp only at hg hΔ hv
  rw [← hp] at hg hΔ hv
  have hcorr : polynomialCorrection p = correction α q.roots := by
    calc
      _ = correction α (genuineCriticalRoots p) :=
        (correction_equiv e (fun z : ↥p.roots.toFinset => (z : ℂ)) (genuineCriticalRoots p)).symm
      _ = _ := congrArg (correction α) hg
  have hdef : polynomialDeficit p = groupedDeficit α t c := by
    unfold polynomialDeficit
    rw [hv]
    exact hΔ
  have hlocal := grouped_equality_iff α hα t (rootWeight_pos m hm) hs c hc0
  have hline : SourceLine α ↔ SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ)) :=
    sourceLine_reindex e (fun z : ↥p.roots.toFinset => (z : ℂ))
  constructor
  · intro heq
    rw [hcorr,hdef] at heq
    rcases hlocal.mp heq.symm with hl | ⟨w,B,hK,hB,ht,hpow⟩
    · exact Or.inl (hline.mp hl)
    · have hequal : m = fun _ => m 0 := funext fun i =>
        rootWeight_injective_values m hm i 0 ((ht i).trans (ht 0).symm)
      refine Or.inr ⟨d+1,m 0,w,p.leadingCoeff,B,hK,hm 0,ha,hB, hp.trans ?_⟩
      exact (congrArg (fun k => C p.leadingCoeff * Source.sourcePolynomial Finset.univ α k)
        hequal).trans (polygon_factorization_of_common_power α hα w B p.leadingCoeff
          (Nat.succ_pos d) hpow)
  · rintro (hl | ⟨K,m',w,A,B,hK,hm',hA,hB,rfl⟩)
    · rw [hcorr,hdef]
      exact (hlocal.mpr (Or.inl (hline.mpr hl))).symm
    · exact polygon_polynomial_equality K m' hK hm' w B A hB hA

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.Isoperimetric -/

section

/-! # From corrected equality to the polygonal isoperimetric criterion -/

noncomputable section
open scoped BigOperators
open Set Polynomial PolynomialGeometry

namespace SchoenbergStarter.Isoperimetric

/-- The sharp coefficient in the planar polygonal isoperimetric inequality. -/
def polygonConstant (k : ℕ) : ℝ := 4 * k * Real.tan (Real.pi / k)

private theorem tan_div_strictMono :
    StrictMonoOn (fun x : ℝ => Real.tan x / x) (Ioo 0 (Real.pi / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro x hx
    have hcos := Real.cos_pos_of_mem_Ioo (show x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
    exact ((Real.hasDerivAt_tan hcos.ne').div (hasDerivAt_id x) hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    have hcos := Real.cos_pos_of_mem_Ioo (show x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩)
    rw [show deriv (fun y : ℝ => Real.tan y / y) x =
      ((1 / Real.cos x ^ 2) * x - Real.tan x * 1) / x ^ 2 from
      ((Real.hasDerivAt_tan hcos.ne').div (hasDerivAt_id x) hx.1.ne').deriv]
    apply div_pos _ (sq_pos_of_pos hx.1)
    rw [Real.tan_eq_sin_div_cos]
    have hs := Real.sin_lt (show 0 < 2*x by linarith [hx.1])
    rw [Real.sin_two_mul] at hs
    field_simp [hcos.ne']
    nlinarith

/-- A non-extreme source strictly lowers the coefficient for the total number of sources. -/
theorem polygonConstant_strict {q k : ℕ} (hq : 3 ≤ q) (hqk : q < k) :
    polygonConstant k < polygonConstant q := by
  have hrq : (2 : ℝ) < q := by exact_mod_cast (show 2 < q by omega)
  have hrk : (q : ℝ) < k := by exact_mod_cast hqk
  have hq0 : (0 : ℝ) < q := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hx (s : ℝ) (hs : 2 < s) : Real.pi/s ∈ Ioo 0 (Real.pi/2) :=
    ⟨div_pos Real.pi_pos (by linarith), div_lt_div_of_pos_left Real.pi_pos (by norm_num) hs⟩
  have h := tan_div_strictMono (hx k (by linarith)) (hx q hrq)
    (div_lt_div_of_pos_left Real.pi_pos hq0 hrk)
  have h' := (div_lt_div_iff₀ (div_pos Real.pi_pos hk0) (div_pos Real.pi_pos hq0)).mp h
  unfold polygonConstant
  field_simp at h'
  nlinarith [Real.pi_pos]

/-- The regularity predicate for a set of distinct complex roots; the exponent is
the actual cardinality of the support. The common power is nonzero. -/
def RegularSupport (s : Finset ℂ) : Prop :=
  ∃ w B : ℂ, B ≠ 0 ∧ ∀ z ∈ s, (z - w) ^ s.card = B

/-- Equal algebraic multiplicities at all distinct roots of the input. -/
def UniformMultiplicity (p : ℂ[X]) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z ∈ p.roots.toFinset, p.roots.count z = m

private theorem binomial_support {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m)
    (w A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) :
    let p : ℂ[X] := C A * ((X-C w)^k-C B)^m
    RegularSupport p.roots.toFinset ∧ UniformMultiplicity p := by
  classical
  let q : ℂ[X] := (X-C w)^k-C B
  have hk0 : k ≠ 0 := by omega
  have hq : q.Monic := by simpa [q] using (monic_X_pow_sub_C B hk0).comp_X_sub_C w
  have hpow (z : ℂ) (hz : z ∈ q.roots) : (z-w)^k = B := by
    apply sub_eq_zero.mp
    simpa [q, Polynomial.IsRoot] using isRoot_of_mem_roots hz
  have hsep : q.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_contra! h
    have hz : z ∈ q.roots := Multiset.count_pos.mp (by omega)
    have hzw : z ≠ w := fun e => by simpa [e,hk0,hB.symm] using hpow z hz
    have hmz : 1 < q.rootMultiplicity z := by simpa only [count_roots] using h
    have hd := ((one_lt_rootMultiplicity_iff_isRoot hq.ne_zero).mp hmz).2
    have hkc : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    simp [q, Polynomial.IsRoot, derivative_pow, hkc, sub_ne_zero.mpr hzw] at hd
  have hroots : (C A * q ^ m).roots = m • q.roots := by rw [roots_C_mul _ hA, roots_pow]
  have hset : (C A * q ^ m).roots.toFinset = q.roots.toFinset := by
    ext z
    simp [hroots, hm.ne']
  have hcard : q.roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hsep, card_roots_complex]
    simp [q,natDegree_sub_C,natDegree_pow]
  change RegularSupport (C A*q^m).roots.toFinset ∧ UniformMultiplicity (C A*q^m)
  constructor
  · rw [hset]
    refine ⟨w,B,hB,fun z hz => ?_⟩
    rw [hcard]; exact hpow z (Multiset.mem_toFinset.mp hz)
  · refine ⟨m,hm,fun z hz => ?_⟩
    rw [hset] at hz
    have hcount := (Multiset.nodup_iff_count_le_one.mp hsep) z
    have hpos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hz)
    rw [hroots, Multiset.count_nsmul, show q.roots.count z = 1 by omega]
    simp

/-- Noncollinear polynomial equality in terms of predicates on its actual finite
support and root counts, without asking the caller to provide a factorization. -/
theorem polynomial_noncollinear_support_iff (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hk : 3 ≤ p.roots.toFinset.card)
    (hline : ¬ SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ))) :
    polynomialDeficit p = polynomialCorrection p ↔
      RegularSupport p.roots.toFinset ∧ UniformMultiplicity p := by
  classical
  rw [polynomial_equality_iff p hn,or_iff_right hline]
  constructor
  · rintro ⟨k,m,w,A,B,hk',hm,hA,hB,hp⟩
    subst p
    exact binomial_support (k := k) (m := m) hk' hm w A B hA hB
  · rintro ⟨⟨w,B,hB,hshape⟩,m,hm,hcount⟩
    obtain ⟨d,e,_,_,hp⟩ := exists_root_enumeration p (by omega)
    let α : Fin (d+1) → ℂ := fun i => e i
    have hα : Function.Injective α := Subtype.val_injective.comp e.injective
    have hK : d+1 = p.roots.toFinset.card := by simpa using Fintype.card_congr e
    have hm' : (fun i => p.roots.count (α i)) = fun _ => m := funext fun i => hcount _ (e i).2
    change p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ α (fun i => p.roots.count (α i)) at hp
    rw [hm'] at hp
    refine ⟨d+1,m,w,p.leadingCoeff,B,by omega,hm,leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hn),hB,?_⟩
    exact hp.trans (polygon_factorization_of_common_power α hα w B p.leadingCoeff (by omega)
      (fun i => hK ▸ hshape _ (e i).2))

/-- All points on one such regular support have the same distance to its centre. -/
private theorem same_radius {s : Finset ℂ} (hs : s.card ≠ 0) {w B : ℂ}
    (h : ∀ z ∈ s, (z-w)^s.card = B) {x y : ℂ} (hx : x ∈ s) (hy : y ∈ s) :
    ‖x-w‖ = ‖y-w‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) hs).mp <| by
    rw [← norm_pow, ← norm_pow, h x hx, h y hy]

/-- No point on the common circle can be hidden inside the hull of the other
points. A supporting linear functional separates the point from all the others. -/
theorem regular_hull_vertices {s v : Finset ℂ} (hreg : RegularSupport s) (hv : v ⊆ s)
    (hull : (s : Set ℂ) ⊆ convexHull ℝ (v : Set ℂ)) : v = s := by
  classical
  refine Finset.Subset.antisymm hv ?_
  intro z hz
  by_contra hnz
  obtain ⟨w,B,_,hsh⟩ := hreg
  have hn : s.card ≠ 0 := (Finset.card_pos.mpr ⟨z,hz⟩).ne'
  let f : ℂ →ₗ[ℝ] ℝ := (z.re-w.re) • Complex.reLm + (z.im-w.im) • Complex.imLm
  have hlt (x : ℂ) (hx : x ∈ v) : f x < f z := by
    have hr := same_radius hn hsh (hv hx) hz
    have hs : Complex.normSq (x-w) = Complex.normSq (z-w) := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hr]
    have hpos := Complex.normSq_pos.mpr (sub_ne_zero.mpr (show x ≠ z from fun e => hnz (e ▸ hx)))
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hs hpos
    change (z.re-w.re)*x.re + (z.im-w.im)*x.im < (z.re-w.re)*z.re + (z.im-w.im)*z.im
    nlinarith
  exact (lt_irrefl (f z)) ((convexHull_min (fun x hx => hlt x hx)
    (convex_halfSpace_lt f.isLinear (f z))) (hull hz))

end SchoenbergStarter.Isoperimetric

end
end

/-! ## SchoenbergStarter.PolygonMetric -/

section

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

end
end

/-! ## SchoenbergStarter.PolygonBoundary -/

section

/-! Recover a regular root support from the turns of an ordered boundary.
The support has its ordinary finite-set meaning, independent of its initial
vertex or its labelling. The edge recurrence is required only inside the
finite boundary chain. -/

noncomputable section

namespace SchoenbergStarter.PolygonMetric

/-- The finite support of an ordered K-edge polygon, omitting the repeated endpoint. -/
def boundaryVertices (K : ℕ) (v : ℕ → ℂ) : Finset ℂ := (Finset.range K).image v

/-- Equal successive edge rotations by 2π/K force the standard vertex
coordinates, with a nonzero scale determined by the first edge. -/
theorem regularVertex_of_edge_turns {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hfirst : v 1 ≠ v 0)
    (hturn : ∀ j : ℕ, j+2 ≤ K →
      v (j+2)-v (j+1) = step K * (v (j+1)-v j)) :
    ∃ w a : ℂ, a ≠ 0 ∧ ∀ j : ℕ, j ≤ K → v j = regularVertex K w a j := by
  let a := (v 1-v 0) / (step K-1)
  have hd : step K - 1 ≠ 0 := sub_ne_zero.mpr ((step_primitive (by omega : K ≠ 0)).ne_one (by omega))
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hfirst) hd
  have he : a * (step K-1) = v 1-v 0 := div_mul_cancel₀ _ hd
  have edge (j : ℕ) (hj : j+1 ≤ K) : v (j+1)-v j = (v 1-v 0) * step K ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hturn j (by omega), ih (by omega), pow_succ]
      ring
  refine ⟨v 0-a, a, ha, ?_⟩
  intro j hj
  induction j with
  | zero => simp [regularVertex]
  | succ j ih =>
    have h := edge j (by omega)
    rw [← he] at h
    rw [show v (j+1) = v j + a*(step K-1)*step K^j by linear_combination h,
      ih (by omega)]
    simp only [regularVertex, pow_succ]
    ring

/-- The regular coordinates are distinct until the chain closes. -/
theorem regularVertex_injOn {K : ℕ} (hK : K ≠ 0) (w a : ℂ) (ha : a ≠ 0) :
    Set.InjOn (regularVertex K w a) (Finset.range K : Set ℕ) := by
  intro i hi j hj eqv
  have ab : a * step K^i = a * step K^j := add_left_cancel eqv
  exact (step_primitive hK).pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    (mul_left_cancel₀ ha ab)

/-- A regular K-gon has K distinct vertices at nonzero scale. -/
theorem card_regular_boundary {K : ℕ} (hK : K ≠ 0) (w a : ℂ) (ha : a ≠ 0) :
    (boundaryVertices K (regularVertex K w a)).card = K := by
  unfold boundaryVertices
  rw [Finset.card_image_of_injOn (regularVertex_injOn hK w a ha), Finset.card_range]

/-- The common-power condition that appears in the grouped equality theorem. -/
theorem regularVertex_common_power {K : ℕ} (hK : K ≠ 0) (w a : ℂ) (j : ℕ) :
    (regularVertex K w a j - w)^K = a^K := by
  have hp : (step K^j)^K=1 := by
    rw [←pow_mul, Nat.mul_comm, pow_mul, (step_primitive hK).pow_eq_one, one_pow]
  simp [regularVertex,mul_pow,hp]

/-- A finite K-element support with a common nonzero K-th power about a
centre is exactly the support of a positively ordered regular K-gon. -/
theorem commonPower_iff_regularBoundary {K : ℕ} (hK : K ≠ 0) (s : Finset ℂ)
    (hs : s.card=K) :
    (∃ w B : ℂ, B ≠ 0 ∧ ∀ z ∈ s, (z-w)^K = B) ↔
      ∃ w a : ℂ, a ≠ 0 ∧ s = boundaryVertices K (regularVertex K w a) := by
  constructor
  · rintro ⟨w,B,hB,hpow⟩
    have hcard : 0 < s.card := by omega
    obtain ⟨z₀,hz₀⟩ := Finset.card_pos.mp hcard
    let a := z₀-w
    have hap : a^K = B := hpow _ hz₀
    have ha : a ≠ 0 := fun hf => hB (by simpa [hf, zero_pow hK] using hap.symm)
    refine ⟨w, a, ha, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro z hz
      have hratio : ((z-w)/a)^K=1 := by rw [div_pow, hpow _ hz, hap, div_self hB]
      letI : NeZero K := ⟨hK⟩
      obtain ⟨j,hj,hjz⟩ := (step_primitive hK).eq_pow_of_pow_eq_one hratio
      apply Finset.mem_image.mpr
      refine ⟨j,Finset.mem_range.mpr hj,?_⟩
      simp only [regularVertex,hjz]
      field_simp
      ring
    · rw [card_regular_boundary hK w a ha, hs]
  · rintro ⟨w,a,ha,rfl⟩
    refine ⟨w,a^K,pow_ne_zero _ ha,?_⟩
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact regularVertex_common_power hK w a j

/-- Transfer the regular-polygon equality to an arbitrary boundary with the
same vertices up to and including the closing vertex. -/
theorem metric_equality_of_regularVertex {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (w a : ℂ) (hv : ∀ j : ℕ, j ≤ K → v j = regularVertex K w a j) :
    orderedPerimeter K v ^ 2 = 4*K*Real.tan (Real.pi/K)*signedArea K v := by
  have per : orderedPerimeter K v = orderedPerimeter K (regularVertex K w a) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hv (j+1) (by omega), hv j (by omega)]
  have area : signedArea K v = signedArea K (regularVertex K w a) := by
    unfold signedArea
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hv (j+1) (by omega), hv j (by omega)]
  rw [per,area,regularPolygon_metric_equality hK]

end SchoenbergStarter.PolygonMetric

end
end

/-! ## SchoenbergStarter.PolygonOrder -/

section

/-! A left-supporting directed traversal of the vertices of a regular polygon takes
the positively ordered neighbour at every step. This permits the metric conclusion
for the given hull boundary, regardless of the starting vertex. -/

noncomputable section

open scoped BigOperators
namespace SchoenbergStarter.PolygonMetric

private theorem cross_common_factor (a x y : ℂ) :
    cross (a*x) (a*y) = Complex.normSq a * cross x y := by
  simp only [cross,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

private theorem cross_unit_chords (x y : ℝ) :
    cross (Complex.exp ((2*x : ℝ) * Complex.I)-1)
      (Complex.exp ((2*y : ℝ) * Complex.I)-1) =
      4 * Real.sin x * Real.sin y * Real.sin (y-x) := by
  have hc (t : ℝ) : Real.cos (2*t)-1 = -2 * Real.sin t ^ 2 := by
    nlinarith [Real.cos_two_mul t,Real.sin_sq_add_cos_sq t]
  simp only [cross,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    sub_zero,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re,hc,
    Real.sin_two_mul,Real.sin_sub]
  ring

private theorem step_pow_exp (K j : ℕ) : step K ^ j =
    Complex.exp ((2*((j:ℝ)*(Real.pi/K)) : ℝ) * Complex.I) := by
  unfold step
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Skipping the positive neighbour puts that neighbour strictly to the
right of the chord, as seen from the initial root of unity. -/
theorem skipped_neighbour_right {K j : ℕ} (hK : 3 ≤ K) (hj : 1 < j) (hjK : j < K) :
    cross (step K ^ j - 1) (step K - 1) < 0 := by
  let t := Real.pi / K
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have ht : 0 < t := div_pos Real.pi_pos hk
  have hj' : (1:ℝ) < j := by exact_mod_cast hj
  have hjK' : (j:ℝ) < K := by exact_mod_cast hjK
  have hid : (K : ℝ) * t = Real.pi := by dsimp [t]; field_simp
  have hb : (j:ℝ)*t < Real.pi := by nlinarith [mul_lt_mul_of_pos_right hjK' ht]
  have hgt : t < (j:ℝ)*t := by nlinarith [mul_lt_mul_of_pos_right hj' ht]
  rw [step_pow_exp]
  change cross (Complex.exp ((2 * ((j:ℝ)*t) : ℝ) * Complex.I)-1)
    (Complex.exp ((2*t : ℝ) * Complex.I)-1) < 0
  rw [cross_unit_chords]
  have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (j:ℝ)*t) hb
  have hs' := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hd := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith : (j:ℝ)*t-t<Real.pi)
  have hd' : Real.sin (t - (j:ℝ)*t) < 0 := by rw [← neg_sub,Real.sin_neg]; linarith
  exact mul_neg_of_pos_of_neg (by positivity) hd'

private theorem step_of_supporting_chord {K : ℕ} (hK : 3 ≤ K) {w a x y : ℂ}
    (ha : a ≠ 0) (hx : x ∈ boundaryVertices K (regularVertex K w a))
    (hy : y ∈ boundaryVertices K (regularVertex K w a)) (hne : y ≠ x)
    (hleft : ∀ z ∈ boundaryVertices K (regularVertex K w a), 0 ≤ cross (y-x) (z-x)) :
    y-w = (x-w) * step K := by
  have hK0 : K ≠ 0 := by omega
  letI : NeZero K := ⟨hK0⟩
  have hpow {z : ℂ} (hz : z ∈ boundaryVertices K (regularVertex K w a)) :
      (z-w)^K = a^K := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact regularVertex_common_power hK0 w a j
  have hx0 : x-w ≠ 0 := by
    intro h
    exact pow_ne_zero K ha (by simpa [h,zero_pow hK0] using (hpow hx).symm)
  have hr : ((y-w)/(x-w)) ^ K = 1 := by
    rw [div_pow,hpow hx,hpow hy,div_self (pow_ne_zero _ ha)]
  obtain ⟨j,hj,hrj⟩ := (step_primitive hK0).eq_pow_of_pow_eq_one hr
  have hy' : y-w = (x-w)*step K^j := by rw [hrj]; field_simp
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at hy'
    exact hne hy'
  have hnext : w+(x-w)*step K ∈ boundaryVertices K (regularVertex K w a) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_image.mpr
    refine ⟨(i+1)%K,Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hK0)), ?_⟩
    have hmod : step K ^ ((i+1)%K) = step K ^ (i+1) := by
      conv_lhs => arg 2; rw [(step_primitive hK0).eq_orderOf]
      exact pow_mod_orderOf _ _
    simp only [regularVertex,hmod,pow_succ]
    ring
  have h1 : j = 1 := by
    by_contra h
    have hsign := skipped_neighbour_right hK (by omega : 1<j) hj
    have hbad := hleft _ hnext
    rw [show y-x=(x-w)*(step K^j-1) by linear_combination hy',
      show w+(x-w)*step K-x=(x-w)*(step K-1) by ring, cross_common_factor] at hbad
    exact (not_lt_of_ge hbad) (mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hx0) hsign)
  simpa only [h1,pow_one] using hy'

/-- Metric equality for the given positively oriented boundary of regular
support. The order is inferred from its actual supporting half-planes. -/
theorem regular_hull_order_equality {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hc : v K = v 0) (hedge : ∀ j < K, v (j+1) ≠ v j)
    (left : ∀ j < K, ∀ x ∈ boundaryVertices K v, 0 ≤ cross (v (j+1)-v j) (x-v j))
    (hreg : ∃ w a : ℂ, a ≠ 0 ∧ boundaryVertices K v = boundaryVertices K (regularVertex K w a)) :
    orderedPerimeter K v ^ 2 = 4*K*Real.tan (Real.pi/K)*signedArea K v := by
  obtain ⟨w,a,ha,he⟩ := hreg
  have hm (j : ℕ) (hj : j < K) : v j ∈ boundaryVertices K v :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have hnext (j : ℕ) (hj : j < K) : v (j+1)-w = (v j-w)*step K := by
    have hy : v (j+1) ∈ boundaryVertices K v := by
      rcases (Nat.succ_le_of_lt hj).eq_or_lt with h|h
      · rw [show j+1=K by omega,hc]; exact hm 0 (by omega)
      · exact hm _ h
    exact step_of_supporting_chord hK ha (he ▸ hm j hj) (he ▸ hy) (hedge j hj)
      (fun z hz => left j hj z (he.symm ▸ hz))
  apply metric_equality_of_regularVertex hK v w (v 0-w)
  intro j hj
  induction j with
  | zero => simp [regularVertex]
  | succ j ih =>
    have h := hnext j (by omega)
    rw [ih (by omega)] at h
    simp only [regularVertex,pow_succ] at *
    linear_combination h

/-- All regular vertices lie in the closed left half-plane of every
positively directed edge of the canonical regular polygon. -/
theorem regular_support_left {K : ℕ} (hK : 3 ≤ K) (w a : ℂ)
    (j : ℕ) (_hj : j < K) (x : ℂ) (hx : x ∈ boundaryVertices K (regularVertex K w a)) :
    0 ≤ cross (regularVertex K w a (j+1)-regularVertex K w a j)
      (x-regularVertex K w a j) := by
  by_cases ha : a=0
  · simp [regularVertex,ha,cross]
  have hK0 : K ≠ 0 := by omega
  letI : NeZero K := ⟨hK0⟩
  let u := regularVertex K w a j-w
  have hup : u^K=a^K := regularVertex_common_power hK0 w a j
  have hu : u ≠ 0 := fun hu => pow_ne_zero K ha (by simpa [hu,zero_pow hK0] using hup.symm)
  have hxpow : (x-w)^K = a^K := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact regularVertex_common_power hK0 w a i
  have hr : ((x-w)/u)^K=1 := by rw [div_pow,hxpow,hup,div_self (pow_ne_zero _ ha)]
  obtain ⟨m,hm,hrm⟩ := (step_primitive hK0).eq_pow_of_pow_eq_one hr
  have hws : x-w=u*step K^m := by rw [hrm]; field_simp
  have hv : regularVertex K w a j=w+u := by dsimp [u]; ring
  have hnext : regularVertex K w a (j+1)-regularVertex K w a j = u*(step K-1) := by
    simp only [u,regularVertex,pow_succ]
    ring
  rw [hnext,hv,show x-(w+u) = u*(step K^m-1) by linear_combination hws,cross_common_factor]
  apply mul_nonneg (Complex.normSq_nonneg _)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [cross]
  rcases (Nat.succ_le_of_lt hm0).eq_or_lt with h|h
  · have hm1 : m=1 := by omega
    simp only [hm1,pow_one,cross]
    ring_nf
    exact le_rfl
  have hbad := skipped_neighbour_right hK (by omega : 1<m) hm
  unfold cross at hbad ⊢
  linarith

end SchoenbergStarter.PolygonMetric

end
end

/-! ## SchoenbergStarter.PolygonAngles -/

section

/-! For any positive side lengths choose a common scale so that their arctangents
sum to π. Strict Jensen provides the sharp perimeter bound and equilateral equality case. -/
noncomputable section
open Finset Real Set
open scoped BigOperators
namespace SchoenbergStarter.PolygonAngles

private theorem polygonAngle_mem {K : ℕ} (hk : 3 ≤ K) :
    0 < Real.pi / K ∧ Real.pi / K < Real.pi / 2 := by
  have hK : (3 : ℝ) ≤ K := by exact_mod_cast hk
  have hp : 0 < (K : ℝ) := by linarith
  exact ⟨by positivity, (div_lt_iff₀ hp).mpr (by nlinarith [Real.pi_pos])⟩

/-- A common positive scale puts the sum of the arctangents at precisely π. -/
theorem exists_angle_scale {K : ℕ} (hK : 3 ≤ K) (l : Fin K → ℝ) (hl : ∀ i, 0 < l i) :
    ∃ s : ℝ, 0 < s ∧ (∑ i, Real.arctan (s * l i)) = Real.pi := by
  let θ := Real.pi / K
  have hθ : 0 < θ ∧ θ < Real.pi / 2 := polygonAngle_mem hK
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2
  have htan : Real.arctan (Real.tan θ) = θ :=
    Real.arctan_tan (by linarith [Real.pi_pos, hθ.1]) hθ.2
  let u := ∑ i, Real.tan θ / l i
  have hu : 0 ≤ u := Finset.sum_nonneg fun i _ => (div_pos ht (hl i)).le
  have hi (i : Fin K) : Real.tan θ / l i ≤ u :=
    Finset.single_le_sum (fun j _ => (div_pos ht (hl j)).le) (Finset.mem_univ i)
  have hb (i : Fin K) : θ ≤ Real.arctan (u * l i) := by
    rw [←htan]
    exact Real.arctan_le_arctan ((div_le_iff₀ (hl i)).mp (hi i))
  let f := fun s : ℝ => ∑ i, Real.arctan (s * l i)
  have hKp : (K:ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have hsum : (∑ _i : Fin K, θ) = Real.pi := by
    simp [θ]
    field_simp
  have hfu : Real.pi ≤ f u := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ => hb i
  have hf0 : f 0 = 0 := by simp [f]
  have hfc : Continuous f := by
    apply continuous_finset_sum
    intro i _
    exact Real.continuous_arctan.comp (continuous_id.mul continuous_const)
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc hu hfc.continuousOn
    (show Real.pi ∈ Set.Icc (f 0) (f u) from ⟨by rw [hf0]; exact Real.pi_pos.le, hfu⟩)
  refine ⟨s, ?_, hs'⟩
  apply lt_of_le_of_ne hs.1
  rintro rfl
  linarith [Real.pi_pos]

private theorem strictConcave_arctan : StrictConcaveOn ℝ (Set.Ioi 0) Real.arctan := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi _) Real.continuous_arctan.continuousOn
  rw [isOpen_Ioi.interior_eq,Real.deriv_arctan]
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]

/-- The scale found above bounds the perimeter, with equality only for equal sides. -/
theorem angle_scale_perimeter {K : ℕ} (hK : 3 ≤ K) (l : Fin K → ℝ) (hl : ∀ i, 0 < l i)
    (s : ℝ) (hs : 0 < s) (hπ : ∑ i, Real.arctan (s * l i) = Real.pi) :
    K * Real.tan (Real.pi / K) ≤ s * ∑ i, l i ∧
      (K * Real.tan (Real.pi / K) = s * ∑ i, l i → ∀ i j, l i = l j) := by
  have hp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  let w : Fin K → ℝ := fun _ => (K:ℝ)⁻¹
  let p : Fin K → ℝ := fun i => s * l i
  have hw (i : Fin K) (_hi : i ∈ (univ : Finset (Fin K))) : 0 < w i := inv_pos.mpr hp
  have hw' : ∑ i, w i = 1 := by simp [w,hp.ne']
  have hm (i : Fin K) (_hi : i ∈ (univ : Finset (Fin K))) : p i ∈ Set.Ioi 0 := mul_pos hs (hl i)
  have g₁ : (∑ i, w i • Real.arctan (p i)) = Real.pi / K := by
    simp only [w,p,smul_eq_mul,←Finset.mul_sum,hπ]
    ring
  have g₂ : (∑ i, w i • p i) = (s * ∑ i, l i) / K := by
    simp only [w,p,smul_eq_mul,←Finset.mul_sum]
    ring
  have hj := strictConcave_arctan.concaveOn.le_map_sum (fun i hi => (hw i hi).le) hw' hm
  rw [g₁,g₂] at hj
  have harg := polygonAngle_mem hK
  have hat : Real.arctan (Real.tan (Real.pi/K)) = Real.pi/K :=
    Real.arctan_tan (by linarith [Real.pi_pos,harg.1]) harg.2
  have htan : Real.tan (Real.pi/K) ≤ (s * ∑ i, l i) / K :=
    Real.arctan_le_arctan_iff.mp (hat.le.trans hj)
  constructor
  · simpa [mul_comm] using (le_div_iff₀ hp).mp htan
  · intro heq i j
    have hm' : (s * ∑ i, l i) / K = Real.tan (Real.pi/K) := by rw [←heq]; field_simp
    have heq' : Real.arctan (∑ i, w i • p i) = ∑ i, w i • Real.arctan (p i) := by
      rw [g₂,g₁,hm',hat]
    have hij := strictConcave_arctan.eq_of_map_sum_eq hw hw' hm heq'.le
      (Finset.mem_univ i) (Finset.mem_univ j)
    exact mul_left_cancel₀ hs.ne' hij

end SchoenbergStarter.PolygonAngles

end
end

/-! ## SchoenbergStarter.PolygonEnergy -/

section

/-! A weighted shoelace inequality for oriented plane polygons. -/
noncomputable section
namespace SchoenbergStarter.PolygonEnergy
open Real Complex

abbrev Edge := ℝ × ℂ
def wedge (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
def cotangent (x : ℝ) : ℝ := Real.cos x / Real.sin x
def angle (l : List Edge) : ℝ := (l.map Prod.fst).sum
def displacement (l : List Edge) : ℂ := (l.map Prod.snd).sum
def energy (l : List Edge) : ℝ := (l.map (fun e => cotangent e.1 * Complex.normSq e.2)).sum
/-- Twice the signed area of the path closed by its endpoint chord. -/
def area2 : List Edge → ℝ
  | [] => 0
  | e :: es => wedge e.2 (displacement es) + area2 es

@[simp] theorem angle_cons (e : Edge) (l : List Edge) : angle (e::l) = e.1 + angle l := by simp [angle]
@[simp] theorem displacement_cons (e : Edge) (l : List Edge) :
    displacement (e::l) = e.2 + displacement l := by simp [displacement]
@[simp] theorem energy_cons (e : Edge) (l : List Edge) :
    energy (e::l) = cotangent e.1 * Complex.normSq e.2 + energy l := by simp [energy]


private theorem cot_diff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a+b < Real.pi) :
    (cotangent a - cotangent (a+b)) * (Real.sin a * Real.sin (a+b)) = Real.sin b := by
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (show a < Real.pi by linarith)
  have hss := Real.sin_pos_of_pos_of_lt_pi (show 0 < a+b by linarith) h
  unfold cotangent
  field_simp [hsa.ne', hss.ne']
  have hd := Real.sin_sub (a+b) a
  rw [show a+b-a=b by ring] at hd
  linarith

private theorem pair_identity (a b : ℝ) (u v : ℂ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b < Real.pi) :
    (cotangent a * Complex.normSq u + cotangent b * Complex.normSq v -
      (cotangent (a+b) * Complex.normSq (u+v) + 2 * wedge u v)) *
      (Real.sin a * Real.sin b * Real.sin (a+b)) =
    Complex.normSq ((Real.sin a : ℂ) * v - (Real.sin b : ℂ) *
      (Complex.exp (((a+b : ℝ) : ℂ) * Complex.I) * u)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < a+b by linarith) hab
  have h1 := cot_diff a b ha hb hab
  have h2 := cot_diff b a hb ha (by linarith)
  rw [add_comm b a] at h2
  let M := Real.sin a * Real.sin b * Real.sin (a+b)
  have hA : (cotangent a-cotangent (a+b))*M = Real.sin b^2 := by
    dsimp [M]; linear_combination Real.sin b * h1
  have hB : (cotangent b-cotangent (a+b))*M = Real.sin a^2 := by
    dsimp [M]; linear_combination Real.sin a * h2
  have hC : cotangent (a+b)*M = Real.cos (a+b)*Real.sin a*Real.sin b := by
    dsimp [M, cotangent]; field_simp
  change _ * M = _
  calc
    _ = ((cotangent a-cotangent (a+b))*M)*Complex.normSq u +
        ((cotangent b-cotangent (a+b))*M)*Complex.normSq v -
        2*(cotangent (a+b)*M)*(u.re*v.re+u.im*v.im) - 2*M*wedge u v := by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
          ring
    _ = _ := by
      rw [hA,hB,hC,Complex.exp_mul_I]
      simp only [Complex.normSq_apply, wedge, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, zero_mul, mul_zero, add_zero, zero_add,
        sub_zero, mul_one, M]
      linear_combination -(Real.sin b^2 * (u.re^2 + u.im^2)) * Real.sin_sq_add_cos_sq (a+b)

theorem pair_bound (a b : ℝ) (u v : ℂ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b < Real.pi) :
    cotangent (a+b)*Complex.normSq (u+v) + 2*wedge u v ≤
    cotangent a*Complex.normSq u + cotangent b*Complex.normSq v := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi ha (show a < π by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi hb (show b < π by linarith)
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < a+b by linarith) hab
  have hr := pair_identity a b u v ha hb hab
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (mul_pos (mul_pos h1 h2) hs)).mp
    (hr.symm ▸ Complex.normSq_nonneg _))

theorem equal_turn (a : ℝ) (u v : ℂ) (ha : 0<a) (h2 : a+a < Real.pi)
    (he : cotangent (a+a)*Complex.normSq (u+v)+2*wedge u v =
      cotangent a*Complex.normSq u+cotangent a*Complex.normSq v) :
    v = Complex.exp (((2*a : ℝ):ℂ)*Complex.I)*u := by
  have id := pair_identity a a u v ha ha h2
  rw [he, sub_self, zero_mul] at id
  have hz := sub_eq_zero.mp (Complex.normSq_eq_zero.mp id.symm)
  have hsin : (Real.sin a : ℂ) ≠ 0 := by exact_mod_cast
    (Real.sin_pos_of_pos_of_lt_pi ha (show a < π by linarith)).ne'
  simpa [two_mul] using mul_left_cancel₀ hsin hz

private theorem angle_nonneg (l : List Edge) (hp : ∀ e ∈ l, 0 < e.1) : 0 ≤ angle l := by
  induction l with
  | nil => simp [angle]
  | cons e l ih => rw [angle_cons]; exact add_nonneg (hp e (by simp)).le (ih (fun x hx => hp _ (by simp [hx])))

private theorem angle_positive {l : List Edge} (hne : l ≠ []) (hp : ∀ e ∈ l, 0 < e.1) :
    0 < angle l := by
  cases l with
  | nil => contradiction
  | cons e l => rw [angle_cons]; exact add_pos_of_pos_of_nonneg (hp e (by simp)) (angle_nonneg l (fun x hx => hp _ (by simp [hx])))

/-- An open chain is bounded below by the energy of its single chord. -/
theorem chord_bound (l : List Edge) (hp : ∀ e ∈ l, 0 < e.1) (ha : angle l < Real.pi) :
    cotangent (angle l)*Complex.normSq (displacement l) + 2*area2 l ≤ energy l := by
  induction l with
  | nil => simp [angle,displacement,area2,energy]
  | cons e l ih =>
    by_cases hn : l = []
    · subst l; simp [angle,displacement,area2,energy,wedge]
    · have he := hp e (by simp)
      have ht : ∀ x ∈ l, 0 < x.1 := fun x hx => hp _ (by simp [hx])
      rw [angle_cons] at ha
      have h := pair_bound e.1 (angle l) e.2 (displacement l) he (angle_positive hn ht) ha
      have hr := ih ht (by linarith)
      rw [angle_cons, displacement_cons,energy_cons,area2]
      linarith

theorem closed_bound (l : List Edge) (hp : ∀ e ∈ l, 0 < e.1) (ha : angle l = Real.pi)
    (hc : displacement l = 0) : 2 * area2 l ≤ energy l := by
  cases l with
  | nil => simp [angle] at ha; linarith [Real.pi_pos]
  | cons e l =>
    rw [angle_cons] at ha
    rw [displacement_cons] at hc
    have he := hp e (by simp)
    have hr := chord_bound l (fun x hx => hp _ (by simp [hx])) (by linarith)
    have hd : displacement l = -e.2 := eq_neg_of_add_eq_zero_right hc
    have hcot : cotangent (angle l) = -cotangent e.1 := by
      rw [show angle l = π - e.1 by linarith]
      simp [cotangent, neg_div]
    rw [hcot,hd, Complex.normSq_neg] at hr
    rw [area2,energy_cons,hd]
    have hw : wedge e.2 (-e.2) = 0 := by simp [wedge]; ring
    rw [hw,zero_add]
    linarith

end SchoenbergStarter.PolygonEnergy

end
end

/-! ## SchoenbergStarter.PolygonInequality -/

section

/-! The polygonal isoperimetric inequality for a closed ordered boundary. The signed
shoelace area and the perimeter are computed from the actual vertex sequence. -/
noncomputable section
open scoped BigOperators
namespace SchoenbergStarter.PolygonInequality
open PolygonMetric PolygonEnergy

/-- The ordered edge chain with a prescribed angle label for each edge. -/
def edgeList (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) : List Edge :=
  (List.range K).map fun j => (θ j, v (j+1) - v j)

private theorem range_list_sum {A : Type*} [AddCommMonoid A] (K : ℕ) (f : ℕ → A) :
    ((List.range K).map f).sum = ∑ j ∈ Finset.range K, f j := by
  induction K with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem edgeList_angle (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) :
    angle (edgeList K v θ) = ∑ j ∈ Finset.range K, θ j := by
  simpa only [angle, edgeList, List.map_map, Function.comp_def] using range_list_sum K θ

theorem edgeList_displacement (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) :
    displacement (edgeList K v θ) = v K - v 0 := by
  unfold displacement edgeList
  simp only [List.map_map, Function.comp_def, range_list_sum, Finset.sum_range_sub]

theorem edgeList_energy (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) :
    PolygonEnergy.energy (edgeList K v θ) =
      ∑ j ∈ Finset.range K, cotangent (θ j) * Complex.normSq (v (j+1)-v j) := by
  unfold PolygonEnergy.energy edgeList
  simp only [List.map_map, Function.comp_def, range_list_sum]

private theorem area2_snoc (es : List Edge) (f : Edge) :
    area2 (es ++ [f]) = area2 es + wedge (displacement es) f.2 := by
  induction es with
  | nil => simp [area2, displacement, wedge]
  | cons e l ih =>
    simp only [List.cons_append, area2, ih, displacement_cons]
    have d : displacement (l ++ [f]) = displacement l + f.2 := by simp [displacement]
    rw [d]
    simp only [wedge, Complex.add_re, Complex.add_im]
    ring

private theorem edgeList_shoelace (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) :
    area2 (edgeList K v θ) =
      (∑ j ∈ Finset.range K, cross (v j) (v (j+1))) - cross (v 0) (v K) := by
  induction K with
  | zero => simp [edgeList, area2, cross]
            ring
  | succ n ih =>
    change area2 ((List.range (n+1)).map _) = _
    rw [List.range_succ, List.map_append, List.map_singleton, area2_snoc]
    change area2 (edgeList n v θ) + wedge (displacement (edgeList n v θ)) (v (n+1) - v n) = _
    rw [ih, edgeList_displacement, Finset.sum_range_succ]
    simp only [wedge, cross, Complex.sub_re, Complex.sub_im]
    ring

theorem edgeList_area2 (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) (hc : v K = v 0) :
    area2 (edgeList K v θ) = 2 * signedArea K v := by
  rw [edgeList_shoelace, hc, signedArea]
  simp only [cross]
  ring

private theorem scaled_edge_energy {s : ℝ} (hs : 0 < s) {d : ℂ} (hd : 0 < ‖d‖) :
    cotangent (Real.arctan (s * ‖d‖)) * Complex.normSq d = ‖d‖ / s := by
  have reciprocal (x : ℝ) : cotangent x = (Real.tan x)⁻¹ := by
    rw [cotangent, Real.tan_eq_sin_div_cos, inv_div]
  rw [reciprocal, Real.tan_arctan, ← Complex.sq_norm]
  field_simp [hs.ne',hd.ne']

private theorem scaled_bound {K : ℕ} (v : ℕ → ℂ) (hc : v K = v 0)
    (hl : ∀ i < K, 0 < ‖v (i+1)-v i‖) (s : ℝ) (hs : 0 < s)
    (hsum : (∑ i : Fin K, Real.arctan (s * ‖v (i.val+1)-v i.val‖)) = Real.pi)
    :
    let θ : ℕ → ℝ := fun i => Real.arctan (s * ‖v (i+1)-v i‖)
    PolygonEnergy.energy (edgeList K v θ) = orderedPerimeter K v / s ∧
      4 * signedArea K v ≤ orderedPerimeter K v / s := by
  dsimp only
  let θ : ℕ → ℝ := fun i => Real.arctan (s * ‖v (i+1)-v i‖)
  have ha : angle (edgeList K v θ) = Real.pi := by
    rw [edgeList_angle, ← Fin.sum_univ_eq_sum_range θ K]
    exact hsum
  have hpos : ∀ e ∈ edgeList K v θ, 0 < e.1 := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact Real.arctan_pos.mpr (mul_pos hs (hl _ (List.mem_range.mp hi)))
  have hzero : displacement (edgeList K v θ) = 0 := by rw [edgeList_displacement, hc, sub_self]
  have h : PolygonEnergy.energy (edgeList K v θ) = orderedPerimeter K v / s := by
    rw [edgeList_energy, orderedPerimeter, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    exact scaled_edge_energy hs (hl _ (Finset.mem_range.mp hj))
  refine ⟨h, ?_⟩
  have H := closed_bound _ hpos ha hzero
  rw [edgeList_area2 _ _ _ hc, h] at H
  linarith

private theorem polygon_sharp_data {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ) (hc : v K = v 0)
    (hside : ∀ i < K, 0 < ‖v (i+1)-v i‖) :
    4 * K * Real.tan (Real.pi / K) * signedArea K v ≤ orderedPerimeter K v ^ 2 ∧
    (orderedPerimeter K v ^ 2 = 4 * K * Real.tan (Real.pi/K) * signedArea K v →
    (∀ i < K, ∀ j < K, ‖v (i+1)-v i‖ = ‖v (j+1)-v j‖) ∧
    2 * area2 (edgeList K v (fun _ => Real.pi/K)) = PolygonEnergy.energy (edgeList K v (fun _ => Real.pi/K))) := by
  let l : Fin K → ℝ := fun i => ‖v (i.val+1) - v i.val‖
  let P := orderedPerimeter K v
  let C := (K : ℝ) * Real.tan (Real.pi/K)
  have hKR : (2:ℝ) < K := by exact_mod_cast (show 2 < K by omega)
  have hKpos : (0:ℝ) < K := by linarith
  have hC : 0 < C := mul_pos hKpos (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
    ((div_lt_iff₀ hKpos).mpr (by nlinarith [Real.pi_pos])))
  have hP : 0 < P := Finset.sum_pos (fun i hi => hside _ (Finset.mem_range.mp hi))
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hlen (i : Fin K) : 0 < l i := hside _ i.isLt
  obtain ⟨s,hs,hsum⟩ := PolygonAngles.exists_angle_scale hK l hlen
  obtain ⟨hp,hrig⟩ := PolygonAngles.angle_scale_perimeter hK l hlen s hs hsum
  have hper : ∑ i, l i = P := Fin.sum_univ_eq_sum_range (fun j => ‖v (j+1)-v j‖) K
  rw [hper] at hp hrig
  change C ≤ s*P at hp
  let θ := fun i : ℕ => Real.arctan (s * ‖v (i+1)-v i‖)
  obtain ⟨henergy,ha⟩ := scaled_bound v hc hside s hs hsum
  change 4 * signedArea K v ≤ P / s at ha
  change PolygonEnergy.energy (edgeList K v θ) = P / s at henergy
  have hfirst := mul_le_mul_of_nonneg_left ha hC.le
  have hsecond : C * (P/s) ≤ P^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hs]
    nlinarith only [mul_le_mul_of_nonneg_right hp hP.le]
  rw [show 4 * K * Real.tan (Real.pi / K) * signedArea K v = C * (4 * signedArea K v) by
    dsimp [C]; ring]
  refine ⟨hfirst.trans hsecond, ?_⟩
  intro eq
  change P^2 = C * (4 * signedArea K v) at eq
  have hmid : C * (P/s) = P^2 := le_antisymm hsecond (eq.le.trans hfirst)
  have harea : 4 * signedArea K v = P / s := mul_left_cancel₀ hC.ne' (eq.symm.trans hmid.symm)
  have hCp : C = s*P := by
    rw [← mul_div_assoc] at hmid
    have h := (div_eq_iff hs.ne').mp hmid
    apply mul_right_cancel₀ hP.ne'
    nlinarith only [h]
  have hequal := hrig hCp
  refine ⟨fun i hi j hj => hequal ⟨i,hi⟩ ⟨j,hj⟩, ?_⟩
  let i₀ : Fin K := ⟨0, by omega⟩
  have hθeq (i : Fin K) : θ i = θ i₀ := by
    change Real.arctan (s*l i) = Real.arctan (s*l i₀)
    rw [hequal i i₀]
  have hθsum : (K:ℝ) * θ i₀ = Real.pi := calc
    _ = ∑ _ : Fin K, θ i₀ := by simp
    _ = ∑ i : Fin K, θ i := Finset.sum_congr rfl (fun i _ => (hθeq i).symm)
    _ = Real.pi := hsum
  have hsingle : θ i₀ = Real.pi / K :=
    (eq_div_iff hKpos.ne').mpr (by simpa only [mul_comm] using hθsum)
  have hel : edgeList K v θ = edgeList K v (fun _ => Real.pi/K) := by
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    change (θ i, _) = ((Real.pi / K), _)
    rw [(hθeq ⟨i,hi'⟩).trans hsingle]
  rw [← hel, edgeList_area2 _ _ _ hc, henergy]
  linarith

/-- The polygonal isoperimetric inequality for every closed boundary with positive edge lengths. -/
theorem closed_iso_bound {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ) (hc : v K = v 0)
    (hside : ∀ i < K, 0 < ‖v (i+1)-v i‖) :
    4 * K * Real.tan (Real.pi / K) * signedArea K v ≤ orderedPerimeter K v ^ 2 :=
  (polygon_sharp_data hK v hc hside).1

/-- Sharpness forces equal side lengths and equality in the constant-angle edge inequality. -/
theorem closed_iso_tight {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ) (hc : v K = v 0)
    (hside : ∀ i < K, 0 < ‖v (i+1)-v i‖)
    (heq : orderedPerimeter K v ^ 2 = 4 * K * Real.tan (Real.pi / K) * signedArea K v) :
    (∀ i < K, ∀ j < K, ‖v (i+1)-v i‖ = ‖v (j+1)-v j‖) ∧
    2 * area2 (edgeList K v (fun _ => Real.pi/K)) = PolygonEnergy.energy (edgeList K v (fun _ => Real.pi/K)) :=
  (polygon_sharp_data hK v hc hside).2 heq

end SchoenbergStarter.PolygonInequality

end
end

/-! ## SchoenbergStarter.PolygonTurns -/

section

/-! Rotation preserves the area of a closed edge chain. Equality in the global
weighted inequality then forces sharpness at each pair of consecutive edges. -/

noncomputable section
namespace SchoenbergStarter.PolygonEnergy

private theorem triangle_wedge_left (a b c : ℂ) : wedge (a+b) c = wedge a c + wedge b c := by
  simp only [wedge, Complex.add_re, Complex.add_im]
  ring

private theorem triangle_wedge_right (a b c : ℂ) : wedge a (b+c) = wedge a b + wedge a c := by
  simp only [wedge, Complex.add_re, Complex.add_im]
  ring

theorem displacement_append (l s : List Edge) :
    displacement (l ++ s) = displacement l + displacement s := by
  simp [displacement]

theorem area2_append (l s : List Edge) :
    area2 (l ++ s) = area2 l + area2 s + wedge (displacement l) (displacement s) := by
  induction l with
  | nil => simp [area2, displacement, wedge]
  | cons e es ih =>
    simp only [List.cons_append, area2, displacement_append, displacement_cons, ih,
      triangle_wedge_left, triangle_wedge_right]
    ring

theorem displacement_rotate (l : List Edge) (j : ℕ) :
    displacement (l.rotate j) = displacement l := ((l.rotate_perm j).map Prod.snd).sum_eq

theorem energy_rotate (l : List Edge) (j : ℕ) :
    energy (l.rotate j) = energy l :=
  ((l.rotate_perm j).map (fun e : Edge => cotangent e.1 * Complex.normSq e.2)).sum_eq

theorem angle_rotate (l : List Edge) (j : ℕ) :
    angle (l.rotate j) = angle l := ((l.rotate_perm j).map Prod.fst).sum_eq

theorem area2_rotate (l : List Edge) (j : ℕ) (hc : displacement l = 0) :
    area2 (l.rotate j) = area2 l := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    cases l with
    | nil => simp
    | cons e es =>
      have hz : displacement es = -e.2 := by
        rw [displacement_cons, add_comm] at hc
        exact eq_neg_of_add_eq_zero_left hc
      have hend : displacement [e] = e.2 := by simp [displacement]
      have hearea : area2 [e] = 0 := by simp [area2, displacement, wedge]
      rw [List.rotate_cons_succ, ih (es++[e])]
      · rw [area2_append, hearea, hend, area2, hz]
        simp [wedge]
        ring
      · rw [displacement_append,hend,hz, neg_add_cancel]

/-- The exact two-edge inequality produced when two adjacent edges are merged. -/
def TightPair (e f : Edge) : Prop :=
  cotangent (e.1+f.1) * Complex.normSq (e.2+f.2) + 2*wedge e.2 f.2 =
    cotangent e.1 * Complex.normSq e.2 + cotangent f.1 * Complex.normSq f.2

private theorem positive_angle (l : List Edge) (hp : ∀ e ∈ l, 0 < e.1) (hn : l ≠ []) :
    0 < angle l := by
  induction l with
  | nil => contradiction
  | cons e es ih =>
    rw [angle_cons]
    have he := hp e (by simp)
    by_cases ht : es = []
    · simpa [ht, angle] using he
    · have htail := ih (fun f hf => hp f (by simp [hf])) ht
      linarith

private theorem tight_first (e f : Edge) (s : List Edge) (hs : s ≠ [])
    (hp : ∀ v ∈ e::f::s, 0 < v.1) (ha : angle (e::f::s) = Real.pi)
    (hc : displacement (e::f::s) = 0) (he : 2*area2 (e::f::s) = energy (e::f::s)) :
    TightPair e f := by
  let m : Edge := (e.1+f.1,e.2+f.2)
  have hap : 0 < e.1 := hp e (by simp)
  have hbp : 0 < f.1 := hp f (by simp)
  have hsp : ∀ v ∈ s, 0 < v.1 := fun v h => hp v (by simp [h])
  have ht := positive_angle s hsp hs
  simp only [angle_cons] at ha
  have localBound := pair_bound e.1 f.1 e.2 f.2 hap hbp (by linarith)
  have merged := closed_bound (m::s)
    (by intro v h; rcases List.mem_cons.mp h with rfl | h
        · exact add_pos hap hbp
        · exact hsp v h)
    (by simpa only [angle_cons, m, add_assoc] using ha)
    (by simpa only [displacement_cons, m, add_assoc] using hc)
  have ha' : area2 (e::f::s) = area2 (m::s) + wedge e.2 f.2 := by
    simp only [area2, displacement_cons, m, triangle_wedge_left, triangle_wedge_right]
    ring
  rw [ha'] at he
  simp only [energy_cons,m] at he merged
  exact le_antisymm localBound (by linarith)

private theorem tight_head_of_length (l : List Edge) (hL : 3 ≤ l.length)
    (hp : ∀ e ∈ l, 0 < e.1) (ha : angle l = Real.pi) (hc : displacement l = 0)
    (he : 2*area2 l = energy l) : TightPair l[0] l[1] := by
  cases l with
  | nil => simp at hL
  | cons e s =>
    cases s with
    | nil => simp at hL
    | cons f ss =>
      have hss : ss ≠ [] := by intro hs; simp [hs] at hL
      exact tight_first e f ss hss hp ha hc he

/-- Sharpness holds at every adjacent pair indexed inside the edge list. -/
theorem tightPair_at (l : List Edge) (hL : 3 ≤ l.length) (hp : ∀ e ∈ l, 0 < e.1)
    (ha : angle l = Real.pi) (hc : displacement l = 0) (he : 2*area2 l = energy l)
    (j : ℕ) (hj : j+1 < l.length) :
    TightPair l[j] l[j+1] := by
  let r := l.rotate j
  have hr : r.length = l.length := List.length_rotate l j
  have hk0 : 0 < r.length := by omega
  have hk1 : 1 < r.length := by omega
  have h0 : r[0] = l[j] := by
    rw [show r[0] = l[(0+j)%l.length]'(Nat.mod_lt _ (by omega)) from List.getElem_rotate l j 0 hk0]
    simp [Nat.mod_eq_of_lt (by omega : j < l.length)]
  have h1 : r[1] = l[j+1] := by
    rw [show r[1] = l[(1+j)%l.length]'(Nat.mod_lt _ (by omega)) from List.getElem_rotate l j 1 hk1]
    simp [Nat.add_comm 1 j,Nat.mod_eq_of_lt hj]
  rw [← h0, ← h1]
  have hrp : ∀ e ∈ r, 0 < e.1 := fun e h => hp e (List.mem_rotate.mp h)
  have hra : angle r = Real.pi := (angle_rotate l j).trans ha
  have hrc : displacement r = 0 := (displacement_rotate l j).trans hc
  have hre : 2*area2 r = energy r := by rwa [area2_rotate l j hc,energy_rotate l j]
  exact tight_head_of_length r (by omega) hrp hra hrc hre

/-- If the equal-angle weighted bound is attained by this closed polygon, each
successive edge is the preceding edge turned through 2π/K. -/
theorem uniform_rotation_at {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hc : displacement ((List.range K).map fun j => (Real.pi/K, v (j+1)-v j)) = 0)
    (he : let l := (List.range K).map fun j => (Real.pi/K, v (j+1)-v j)
          2*area2 l = energy l)
    (j : ℕ) (hj : j+2 ≤ K) :
    v (j+2)-v (j+1) = Complex.exp (((2*(Real.pi/K):ℝ):ℂ)*Complex.I)*(v (j+1)-v j) := by
  let a := Real.pi/(K:ℝ)
  let l : List Edge := (List.range K).map fun t => (a,v (t+1)-v t)
  have hkR : (2:ℝ) < K := by exact_mod_cast (show 2 < K by omega)
  have ha : 0 < a := div_pos Real.pi_pos (by linarith)
  have h2 : a+a < Real.pi := by
    change Real.pi/K + Real.pi/K < Real.pi
    rw [← add_div, div_lt_iff₀ (by linarith : (0:ℝ)<K)]
    nlinarith [Real.pi_pos]
  have hl : l.length = K := by simp [l]
  have hpos : ∀ e ∈ l, 0 < e.1 := by
    intro e h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact ha
  have hang : angle l = Real.pi := by
    simp [l, angle, Function.comp_def, a, nsmul_eq_mul]
    field_simp
  have ht := tightPair_at l (by omega) hpos hang hc he j (by omega)
  apply equal_turn a _ _ ha h2
  simpa [TightPair, l] using ht

end SchoenbergStarter.PolygonEnergy

end
end

/-! ## SchoenbergStarter.PolygonSharp -/

section

/-! The complete equality test for closed polygonal chains. It permits
nonconvex chains, repeated nonadjacent vertices, and arbitrary labels after
the closing vertex. The positive orientation is recorded by the signed area. -/

noncomputable section

namespace SchoenbergStarter.PolygonMetric

/-- Sharp polygonal isoperimetry, with rigidity proved for the input
coordinates. Every directed side must have positive length. -/
theorem closed_iso_equality_iff_regularVertex {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hc : v K = v 0) (hside : ∀ j < K, 0 < ‖v (j+1)-v j‖) :
    orderedPerimeter K v ^ 2 = 4*K*Real.tan (Real.pi/K)*signedArea K v ↔
      ∃ w a : ℂ, a ≠ 0 ∧ ∀ j : ℕ, j ≤ K → v j = regularVertex K w a j := by
  constructor
  · intro he
    obtain ⟨_, henergy⟩ := PolygonInequality.closed_iso_tight hK v hc hside he
    have hdisp := PolygonInequality.edgeList_displacement K v (fun _ => Real.pi/K)
    rw [hc, sub_self] at hdisp
    apply regularVertex_of_edge_turns hK v
    · have hpos := hside 0 (by omega)
      simpa using (sub_ne_zero.mp (norm_pos_iff.mp hpos))
    · intro j hj
      exact PolygonEnergy.uniform_rotation_at hK v hdisp henergy j hj
  · rintro ⟨w,a,_,hv⟩
    exact metric_equality_of_regularVertex hK v w a hv

/-- In the sharp case all input vertices lie on a common nonzero K-th
power locus. Every one of the K vertices is distinct. -/
theorem closed_iso_sharp_support {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hc : v K = v 0) (hside : ∀ j < K, 0 < ‖v (j+1)-v j‖)
    (he : orderedPerimeter K v ^ 2 = 4*K*Real.tan (Real.pi/K)*signedArea K v) :
    (boundaryVertices K v).card = K ∧
      ∃ w B : ℂ, B ≠ 0 ∧ ∀ z ∈ boundaryVertices K v, (z-w)^K = B := by
  obtain ⟨w,a,ha,hv⟩ := (closed_iso_equality_iff_regularVertex hK v hc hside).1 he
  have hs : boundaryVertices K v = boundaryVertices K (regularVertex K w a) := by
    apply Finset.image_congr
    intro j hj
    exact hv j (Finset.mem_range.mp hj).le
  rw [hs]
  refine ⟨card_regular_boundary (by omega) w a ha, w, a^K, pow_ne_zero _ ha, ?_⟩
  intro z hz
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  exact regularVertex_common_power (by omega) w a j

end SchoenbergStarter.PolygonMetric

end
end

/-! ## SchoenbergStarter.IsoperimetricHull -/

section

/-! # Isoperimetric equality for the convex hull of the roots

A boundary is specified by a closed counterclockwise list of distinct vertices
chosen from the roots. Its convex hull contains all the roots. Thus roots in
the interior or on a straight side are allowed, and both metric quantities in
the conclusion are computed from the same ordered hull. -/

noncomputable section
open scoped BigOperators
open Set Polynomial
namespace SchoenbergStarter.Isoperimetric
open PolygonMetric

/-- Geometric presentation of a counterclockwise hull of a noncollinear finite
support. All points lie to the left of every oriented edge. -/
structure HullBoundary (s : Finset ℂ) (q : ℕ) (v : ℕ → ℂ) : Prop where
  three_le : 3 ≤ q
  closed : v q = v 0
  distinct : Set.InjOn v (Finset.range q : Set ℕ)
  from_support : boundaryVertices q v ⊆ s
  encloses : (s : Set ℂ) ⊆ convexHull ℝ (boundaryVertices q v : Set ℂ)
  counterclockwise : ∀ j < q, ∀ z ∈ boundaryVertices q v,
    0 ≤ cross (v (j+1)-v j) (z-v j)

private theorem boundary_card {s q v} (b : HullBoundary s q v) :
    (boundaryVertices q v).card = q := by
  unfold boundaryVertices
  rw [Finset.card_image_of_injOn b.distinct, Finset.card_range]

private theorem hull_edges_ne {s q v} (b : HullBoundary s q v) (j : ℕ) (hj : j < q) :
    v (j+1) ≠ v j := by
  intro eq
  by_cases h : j+1 < q
  · have := b.distinct (Finset.mem_range.mpr h) (Finset.mem_range.mpr hj) eq
    omega
  · have he : j+1 = q := by omega
    rw [he,b.closed] at eq
    have hz := b.distinct (Finset.mem_range.mpr (show 0 < q by have := b.three_le; omega))
      (Finset.mem_range.mpr hj) eq
    have := b.three_le
    omega

private theorem constant_pos {k : ℕ} (hk : 3 ≤ k) : 0 < polygonConstant k := by
  have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 < (k : ℝ) := by linarith
  have ht := Real.tan_pos_of_pos_of_lt_pi_div_two (div_pos Real.pi_pos hpos)
    (show Real.pi/k < Real.pi/2 from (div_lt_iff₀ hpos).mpr (by nlinarith [Real.pi_pos]))
  exact mul_pos (mul_pos (by norm_num) hpos) ht

private theorem noncollinear_card (s : Finset ℂ)
    (hline : ¬ SourceLine (fun z : ↥s => (z : ℂ))) : 3 ≤ s.card := by
  classical
  by_contra! h
  apply hline
  by_cases h₁ : s.card ≤ 1
  · obtain ⟨x,hx⟩ := Finset.card_le_one_iff_subset_singleton.mp h₁
    refine ⟨x,1,one_ne_zero,fun z => ⟨0,?_⟩⟩
    have hz := Finset.mem_singleton.mp (hx z.property)
    simpa using hz
  · obtain ⟨x,y,hxy,hs⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
    refine ⟨x,y-x,sub_ne_zero.mpr hxy.symm,fun z => ?_⟩
    have hmem (a : ℂ) (ha : a ∈ s) : a = x ∨ a = y := by
      rw [hs] at ha
      simpa using ha
    rcases hmem z z.property with hx|hy
    · exact ⟨0,by simp [hx]⟩
    · exact ⟨1,by simp [hy]⟩

/-- The number in the sharp coefficient is the number of *roots*, which can
exceed the number of vertices on the hull. Equality forces the two to agree. -/
theorem support_hull_equality_iff {s : Finset ℂ} {q : ℕ} {v : ℕ → ℂ}
    (b : HullBoundary s q v) :
    RegularSupport s ↔
      orderedPerimeter q v ^ 2 = polygonConstant s.card * signedArea q v := by
  classical
  have hq : 3 ≤ q := b.three_le
  have hqK : q ≤ s.card := (boundary_card b).symm ▸ Finset.card_le_card b.from_support
  have hside (j : ℕ) (hj : j < q) : 0 < ‖v (j+1)-v j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hull_edges_ne b j hj))
  have hB := PolygonInequality.closed_iso_bound hq v b.closed hside
  change polygonConstant q * signedArea q v ≤ orderedPerimeter q v ^ 2 at hB
  constructor
  · intro h
    have eqS := regular_hull_vertices h b.from_support b.encloses
    have hK : s.card = q := eqS ▸ boundary_card b
    have hc : ∃ w B : ℂ, B ≠ 0 ∧ ∀ z ∈ s, (z-w)^q = B := by
      simpa only [← hK] using h
    have hr := (commonPower_iff_regularBoundary (by omega : q ≠ 0) s hK).mp hc
    rw [hK]
    exact regular_hull_order_equality hq v b.closed (hull_edges_ne b) b.counterclockwise (eqS ▸ hr)
  · intro eq
    have hp : 0 < orderedPerimeter q v := by
      unfold orderedPerimeter
      apply Finset.sum_pos
      · intro j hj; exact hside j (Finset.mem_range.mp hj)
      · exact ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hS : 0 < signedArea q v := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos (constant_pos (show 3 ≤ s.card by omega)).le h
      nlinarith [sq_pos_of_pos hp]
    have hK : q = s.card := by
      by_contra hn
      have strict := mul_lt_mul_of_pos_right (polygonConstant_strict hq (lt_of_le_of_ne hqK hn)) hS
      linarith
    have eqS : boundaryVertices q v = s :=
      Finset.eq_of_subset_of_card_le b.from_support (by rw [boundary_card b,hK])
    have hqeq : orderedPerimeter q v ^ 2 = polygonConstant q * signedArea q v := hK ▸ eq
    obtain ⟨w,a,ha,hv⟩ := (closed_iso_equality_iff_regularVertex hq v b.closed hside).mp hqeq
    refine ⟨w, a^q, pow_ne_zero _ ha,?_⟩
    intro z hz
    rw [← eqS] at hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    rw [← hK,hv i (Finset.mem_range.mp hi).le]
    exact regularVertex_common_power (by omega) w a i

/-- The stated equivalence for any ordered convex hull of the polynomial roots,
with actual perimeter, shoelace area, and algebraic multiplicities. -/
theorem polynomial_hull_equality_iff (p : ℂ[X]) {q : ℕ} {v : ℕ → ℂ}
    (hline : ¬ SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ)))
    (b : HullBoundary p.roots.toFinset q v) :
    polynomialDeficit p = polynomialCorrection p ↔
      orderedPerimeter q v ^ 2 = polygonConstant p.roots.toFinset.card * signedArea q v ∧
        UniformMultiplicity p := by
  have hk := noncollinear_card p.roots.toFinset hline
  have hn := p.roots.toFinset_card_le
  rw [card_roots_complex] at hn
  rw [polynomial_noncollinear_support_iff p (by omega) hk hline,
    support_hull_equality_iff b]

/-- Unconditional polynomial endpoint: the caller supplies the noncollinear
polynomial alone. At equality a counterclockwise hull traversal is constructed;
conversely any sharp traversal certifies the geometric alternative. -/
theorem polynomial_isoperimetric_iff (p : ℂ[X])
    (hline : ¬ SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ))) :
    polynomialDeficit p = polynomialCorrection p ↔
      UniformMultiplicity p ∧ ∃ (q : ℕ) (v : ℕ → ℂ),
        HullBoundary p.roots.toFinset q v ∧
        orderedPerimeter q v ^ 2 = polygonConstant p.roots.toFinset.card * signedArea q v := by
  classical
  have hk := noncollinear_card p.roots.toFinset hline
  constructor
  · intro e
    have hn := p.roots.toFinset_card_le
    rw [card_roots_complex] at hn
    obtain ⟨hs,hm⟩ := (polynomial_noncollinear_support_iff p (by omega) hk hline).mp e
    obtain ⟨w,a,ha,hset⟩ := (commonPower_iff_regularBoundary (by omega) p.roots.toFinset rfl).mp hs
    let K := p.roots.toFinset.card
    refine ⟨hm,K,regularVertex K w a,?_, regularPolygon_metric_equality hk w a⟩
    refine ⟨hk,regularVertex_closes (by omega : K ≠ 0) w a,
      regularVertex_injOn (by omega : K ≠ 0) w a ha,?_,?_,regular_support_left hk w a⟩
    · exact hset.ge
    · exact hset ▸ subset_convexHull ℝ _
  · rintro ⟨hm,q,v,b,h⟩
    exact (polynomial_hull_equality_iff p hline b).mpr ⟨h,hm⟩

end SchoenbergStarter.Isoperimetric

end
end

/-! ## PolynomialGeometry.Copies -/

section

/-!
# Repeated source groups and inherited modes

The equal-copy model splits orthogonally into normalized group indicators
and the within-group zero-sum spaces. The latter are invariant and carry
the scalar source values. This gives the intrinsic form of the inherited
mode decomposition in Theorem 2.1.
-/

open scoped BigOperators ComplexConjugate Matrix
open Matrix

noncomputable section
namespace PolynomialGeometry.Copies

variable {ι : Type*}

abbrev CopyIndex (m : ι → ℕ) := (j : ι) × Fin (m j + 1)

def groupScale (m : ι → ℕ) (j : ι) : ℂ :=
  (Real.sqrt ((m j + 1 : ℕ) : ℝ) : ℂ)

theorem groupScale_ne_zero (m : ι → ℕ) (j : ι) : groupScale m j ≠ 0 := by
  unfold groupScale
  exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < ((m j + 1 : ℕ) : ℝ)))

theorem groupScale_sq (m : ι → ℕ) (j : ι) :
    groupScale m j * groupScale m j = (m j + 1 : ℕ) := by
  unfold groupScale
  norm_cast
  exact Real.mul_self_sqrt (by positivity)

@[simp] theorem star_groupScale (m : ι → ℕ) (j : ι) :
    star (groupScale m j) = groupScale m j := by simp [groupScale]

/-- The normalized group-indicator lift. -/
def groupLift (m : ι → ℕ) (y : ι → ℂ) : CopyIndex m → ℂ :=
  fun c => y c.1 / groupScale m c.1

/-- The adjoint of the normalized group-indicator lift. -/
def groupReduce (m : ι → ℕ) (x : CopyIndex m → ℂ) : ι → ℂ :=
  fun j => (∑ k, x ⟨j, k⟩) / groupScale m j

theorem groupReduce_groupLift (m : ι → ℕ) (y : ι → ℂ) :
    groupReduce m (groupLift m y) = y := by
  funext j
  simp only [groupReduce, groupLift, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hs := groupScale_sq m j
  have hn := groupScale_ne_zero m j
  field_simp
  linear_combination -(y j) * hs

/-- The group reduction is the Hermitian adjoint of the indicator lift. -/
theorem groupLift_adjoint [Fintype ι] (m : ι → ℕ) (y : ι → ℂ) (x : CopyIndex m → ℂ) :
    star (groupLift m y) ⬝ᵥ x = star y ⬝ᵥ groupReduce m x := by
  simp only [dotProduct, Fintype.sum_sigma, groupLift, Pi.star_apply, star_div₀,
    star_groupScale, groupReduce]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Finset.mul_sum]
  ring

/-- Normalized group indicators preserve the Hermitian inner product. -/
theorem groupLift_isometry [Fintype ι] (m : ι → ℕ) (x y : ι → ℂ) :
    star (groupLift m x) ⬝ᵥ groupLift m y = star x ⬝ᵥ y := by
  rw [groupLift_adjoint, groupReduce_groupLift]

/-- Remove the group averages; what remains has zero sum in every group. -/
def groupResidual (m : ι → ℕ) (x : CopyIndex m → ℂ) : CopyIndex m → ℂ :=
  x - groupLift m (groupReduce m x)

theorem groupReduce_sub (m : ι → ℕ) (x y : CopyIndex m → ℂ) :
    groupReduce m (x - y) = groupReduce m x - groupReduce m y := by
  ext j
  simp [groupReduce, Finset.sum_sub_distrib, sub_div]

theorem groupResidual_reduce_zero (m : ι → ℕ) (x : CopyIndex m → ℂ) :
    groupReduce m (groupResidual m x) = 0 := by
  rw [groupResidual, groupReduce_sub, groupReduce_groupLift, sub_self]

theorem groupResidual_orthogonal [Fintype ι] (m : ι → ℕ) (x : CopyIndex m → ℂ) (y : ι → ℂ) :
    star (groupLift m y) ⬝ᵥ groupResidual m x = 0 := by
  rw [groupLift_adjoint, groupResidual_reduce_zero, dotProduct_zero]

theorem copy_orthogonal_decomposition (m : ι → ℕ) (x : CopyIndex m → ℂ) :
    x = groupLift m (groupReduce m x) + groupResidual m x := by
  simp [groupResidual]

/-- The copied source diagonal. -/
def copyAction (m : ι → ℕ) (α : ι → ℂ) (x : CopyIndex m → ℂ) : CopyIndex m → ℂ :=
  fun c => α c.1 * x c

theorem copyAction_groupLift (m : ι → ℕ) (α y : ι → ℂ) :
    copyAction m α (groupLift m y) = groupLift m (fun j => α j * y j) := by
  ext c
  simp [copyAction, groupLift, mul_div_assoc]

theorem groupReduce_copyAction (m : ι → ℕ) (α : ι → ℂ) (x : CopyIndex m → ℂ) :
    groupReduce m (copyAction m α x) = fun j => α j * groupReduce m x j := by
  ext j
  simp [groupReduce, copyAction, ← Finset.mul_sum, mul_div_assoc]

/-- All within-group zero-sum vectors are preserved by the source diagonal. -/
theorem inherited_invariant (m : ι → ℕ) (α : ι → ℂ) (x : CopyIndex m → ℂ)
    (hx : groupReduce m x = 0) : groupReduce m (copyAction m α x) = 0 := by
  rw [groupReduce_copyAction, hx]
  ext j
  simp

/-- A vector supported on a single source group is acted on by that scalar. -/
theorem single_group_eigenvector (m : ι → ℕ) (α : ι → ℂ)
    (x : CopyIndex m → ℂ) (j : ι) (hx : ∀ c, c.1 ≠ j → x c = 0) :
    copyAction m α x = α j • x := by
  classical
  ext c
  by_cases h : c.1 = j
  · simp [copyAction, h]
  · simp [copyAction, hx c h]

/-- Zero output passes exactly to grouped coordinates; residual modes are invisible. -/
theorem copy_output_eq_group_output [Fintype ι] (m : ι → ℕ) (b : ι → ℂ) (x : CopyIndex m → ℂ) :
    star (groupLift m b) ⬝ᵥ x = star b ⬝ᵥ groupReduce m x :=
  groupLift_adjoint m b x

/-- The zero-output splitting is exact, with a mutually orthogonal inherited part. -/
theorem zero_output_orthogonal_splitting [Fintype ι] (m : ι → ℕ)
    (b : ι → ℂ) (x : CopyIndex m → ℂ)
    (hx : star (groupLift m b) ⬝ᵥ x = 0) :
    ∃ y : ι → ℂ, ∃ r : CopyIndex m → ℂ,
      x = groupLift m y + r ∧ star b ⬝ᵥ y = 0 ∧
      groupReduce m r = 0 ∧ (∀ z, star (groupLift m z) ⬝ᵥ r = 0) := by
  refine ⟨groupReduce m x, groupResidual m x, copy_orthogonal_decomposition m x, ?_,
    groupResidual_reduce_zero m x, groupResidual_orthogonal m x⟩
  simpa only [groupLift_adjoint] using hx

theorem groupLift_add (m : ι → ℕ) (x y : ι → ℂ) :
    groupLift m (x + y) = groupLift m x + groupLift m y := by
  ext c
  simp [groupLift, add_div]

theorem groupLift_sub (m : ι → ℕ) (x y : ι → ℂ) :
    groupLift m (x - y) = groupLift m x - groupLift m y := by
  ext c
  simp [groupLift, sub_div]

theorem groupLift_smul (m : ι → ℕ) (a : ℂ) (y : ι → ℂ) :
    groupLift m (a • y) = a • groupLift m y := by
  ext c
  simp [groupLift, mul_div_assoc]

theorem groupReduce_add (m : ι → ℕ) (x y : CopyIndex m → ℂ) :
    groupReduce m (x + y) = groupReduce m x + groupReduce m y := by
  ext j
  simp [groupReduce, Finset.sum_add_distrib, add_div]

theorem copyAction_add (m : ι → ℕ) (α : ι → ℂ) (x y : CopyIndex m → ℂ) :
    copyAction m α (x + y) = copyAction m α x + copyAction m α y := by
  ext c
  simp [copyAction, mul_add]

/-- Full equal-copy zero dynamics, with its output-canceling feedback. -/
def copyZeroAction [Fintype ι] (m : ι → ℕ) (α b : ι → ℂ)
    (x : CopyIndex m → ℂ) : CopyIndex m → ℂ :=
  copyAction m α x - (star (groupLift m b) ⬝ᵥ copyAction m α x) • groupLift m b

/-- Grouped zero dynamics before choosing its orthonormal basis. -/
def groupZeroAction [Fintype ι] (α b y : ι → ℂ) : ι → ℂ :=
  (fun j => α j * y j) - (star b ⬝ᵥ (fun j => α j * y j)) • b

/-- The operator itself splits into grouped zero dynamics and the inherited
scalar source action. This is the block-diagonal assertion in intrinsic coordinates. -/
theorem zero_dynamics_block_decomposition [Fintype ι] (m : ι → ℕ)
    (α b y : ι → ℂ) (r : CopyIndex m → ℂ) (hr : groupReduce m r = 0) :
    copyZeroAction m α b (groupLift m y + r) =
      groupLift m (groupZeroAction α b y) + copyAction m α r := by
  have houtput : star (groupLift m b) ⬝ᵥ copyAction m α (groupLift m y + r) =
      star b ⬝ᵥ (fun j => α j * y j) := by
    rw [groupLift_adjoint, groupReduce_copyAction, groupReduce_add,
      groupReduce_groupLift, hr, add_zero]
  rw [copyZeroAction, houtput, copyAction_add, copyAction_groupLift,
    groupZeroAction, groupLift_sub, groupLift_smul]
  abel


/-- Square-root group masses lift to the constant equal-copy source column. -/
theorem groupLift_weighted_source (m : ι → ℕ) (N : ℂ) :
    groupLift m (fun j => groupScale m j / N) = fun _ => 1 / N := by
  ext c
  simp only [groupLift]
  rw [div_right_comm, div_self (groupScale_ne_zero m c.1)]

/-- Resolution of the identity by the source column and compression columns. -/
theorem compression_projection (d : ℕ) (b : Fin (d + 1) → ℂ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) :
    Q * Qᴴ = 1 - vecMulVec b (star b) := by
  have hU := Matrix.mul_eq_one_comm.mp
    (CompressionDet.sourceCoordinates_unitary d b Q hb hQ hbQ)
  ext i j
  have hij := congrFun (congrFun hU i) j
  rw [Matrix.mul_apply, Fin.sum_univ_succ] at hij
  simp only [Matrix.conjTranspose_apply, CompressionDet.sourceCoordinates_zero,
    CompressionDet.sourceCoordinates_succ] at hij
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  linear_combination hij

/-- Choosing `Q` identifies the grouped zero dynamics with `Qᴴ diag(α) Q`. -/
theorem groupZeroAction_compression (d : ℕ) (α b : Fin (d + 1) → ℂ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) (ξ : Fin d → ℂ) :
    groupZeroAction α b (Q *ᵥ ξ) = Q *ᵥ ((Qᴴ * diagonal α * Q) *ᵥ ξ) := by
  have heq : Q *ᵥ ((Qᴴ * diagonal α * Q) *ᵥ ξ) =
      (Q * Qᴴ) *ᵥ (diagonal α *ᵥ (Q *ᵥ ξ)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hD : diagonal α *ᵥ (Q *ᵥ ξ) = (fun j => α j * (Q *ᵥ ξ) j) := by
    ext j
    exact Matrix.mulVec_diagonal _ _ _
  rw [heq, compression_projection d b Q hb hQ hbQ,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hD]
  ext j
  simp [groupZeroAction, mul_comm]


/-- The full copy zero dynamics in grouped compression coordinates. -/
theorem copy_compression_block_action (d : ℕ) (m : Fin (d + 1) → ℕ)
    (α b : Fin (d + 1) → ℂ) (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (ξ : Fin d → ℂ) (r : CopyIndex m → ℂ) (hr : groupReduce m r = 0) :
    copyZeroAction m α b (groupLift m (Q *ᵥ ξ) + r) =
      groupLift m (Q *ᵥ ((Qᴴ * diagonal α * Q) *ᵥ ξ)) + copyAction m α r := by
  rw [zero_dynamics_block_decomposition m α b _ r hr,
    groupZeroAction_compression d α b Q hb hQ hbQ]

/-- Every group vector orthogonal to the source has compression coordinates. -/
theorem grouped_coordinate_reconstruction (d : ℕ) (b : Fin (d + 1) → ℂ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (y : Fin (d + 1) → ℂ) (hy : star b ⬝ᵥ y = 0) :
    Q *ᵥ (Qᴴ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, compression_projection d b Q hb hQ hbQ,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hy]
  simp

/-- Completeness of the grouped-plus-inherited coordinates on the full zero-output space. -/
theorem copy_zero_output_coordinates (d : ℕ) (m : Fin (d + 1) → ℕ)
    (b : Fin (d + 1) → ℂ) (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (x : CopyIndex m → ℂ) (hx : star (groupLift m b) ⬝ᵥ x = 0) :
    ∃ ξ : Fin d → ℂ, ∃ r : CopyIndex m → ℂ,
      x = groupLift m (Q *ᵥ ξ) + r ∧ groupReduce m r = 0 := by
  have hy : star b ⬝ᵥ groupReduce m x = 0 := by
    simpa only [groupLift_adjoint] using hx
  refine ⟨Qᴴ *ᵥ groupReduce m x, groupResidual m x, ?_, groupResidual_reduce_zero m x⟩
  rw [grouped_coordinate_reconstruction d b Q hb hQ hbQ _ hy]
  exact copy_orthogonal_decomposition m x


/-- Every grouped-plus-inherited coordinate pair gives a full zero-output vector. -/
theorem copy_coordinates_zero_output (d : ℕ) (m : Fin (d + 1) → ℕ)
    (b : Fin (d + 1) → ℂ) (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (ξ : Fin d → ℂ) (r : CopyIndex m → ℂ) (hr : groupReduce m r = 0) :
    star (groupLift m b) ⬝ᵥ (groupLift m (Q *ᵥ ξ) + r) = 0 := by
  rw [groupLift_adjoint, groupReduce_add, groupReduce_groupLift, hr, add_zero,
    Matrix.dotProduct_mulVec]
  have hrow : star b ᵥ* Q = 0 := by
    ext j
    exact hbQ j
  rw [hrow, zero_dotProduct]

/-- The decomposition coordinates are unique. -/
theorem copy_coordinates_unique (d : ℕ) (m : Fin (d + 1) → ℕ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ) (hQ : Qᴴ * Q = 1)
    (ξ η : Fin d → ℂ) (r s : CopyIndex m → ℂ)
    (hr : groupReduce m r = 0) (hs : groupReduce m s = 0)
    (heq : groupLift m (Q *ᵥ ξ) + r = groupLift m (Q *ᵥ η) + s) :
    ξ = η ∧ r = s := by
  have hy := congrArg (groupReduce m) heq
  rw [groupReduce_add, groupReduce_add, groupReduce_groupLift,
    groupReduce_groupLift, hr, hs, add_zero, add_zero] at hy
  have hξη := congrArg (fun y => Qᴴ *ᵥ y) hy
  change Qᴴ *ᵥ (Q *ᵥ ξ) = Qᴴ *ᵥ (Q *ᵥ η) at hξη
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec,
    Matrix.one_mulVec] at hξη
  refine ⟨hξη, ?_⟩
  rw [hξη] at heq
  exact add_left_cancel heq


/-- The combined grouped and inherited coordinates preserve the Hermitian
inner product. Together with completeness, uniqueness and block action this
is the unitary decomposition stated intrinsically. -/
theorem copy_coordinates_isometry (d : ℕ) (m : Fin (d + 1) → ℕ)
    (Q : Matrix (Fin (d + 1)) (Fin d) ℂ) (hQ : Qᴴ * Q = 1)
    (ξ η : Fin d → ℂ) (r s : CopyIndex m → ℂ)
    (hr : groupReduce m r = 0) (hs : groupReduce m s = 0) :
    star (groupLift m (Q *ᵥ ξ) + r) ⬝ᵥ (groupLift m (Q *ᵥ η) + s) =
      star ξ ⬝ᵥ η + star r ⬝ᵥ s := by
  have h1 : star (groupLift m (Q *ᵥ ξ)) ⬝ᵥ s = 0 := by
    rw [groupLift_adjoint, hs, dotProduct_zero]
  have h2 : star r ⬝ᵥ groupLift m (Q *ᵥ η) = 0 := by
    rw [star_dotProduct, groupLift_adjoint, hr, dotProduct_zero, star_zero]
  have h3 : star (Q *ᵥ ξ) ⬝ᵥ (Q *ᵥ η) = star ξ ⬝ᵥ η := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hQ, Matrix.vecMul_one]
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    h1, h2, add_zero, zero_add, groupLift_isometry, h3]


/-- The inherited subspace is exactly the product of the individual zero-sum spaces. -/
theorem groupReduce_eq_zero_iff (m : ι → ℕ) (x : CopyIndex m → ℂ) :
    groupReduce m x = 0 ↔ ∀ j, ∑ k, x ⟨j, k⟩ = 0 := by
  simp only [funext_iff, groupReduce, Pi.zero_apply, div_eq_zero_iff,
    groupScale_ne_zero, or_false]

/-- For integer masses, the article's normalized grouped source lifts to the
normalized constant source vector in the equal-copy model. -/
theorem normalizedSource_copies (d : ℕ) (m : Fin (d + 1) → ℕ) :
    groupLift m (CompressionDet.normalizedSource d (fun j => ((m j + 1 : ℕ) : ℝ))) =
      fun _ => 1 / (Real.sqrt (∑ j, ((m j + 1 : ℕ) : ℝ)) : ℂ) := by
  unfold CompressionDet.normalizedSource
  simpa only [groupScale, Complex.ofReal_div] using
    groupLift_weighted_source m (Real.sqrt (∑ j, ((m j + 1 : ℕ) : ℝ)) : ℂ)

/-- The sum functional for one repeated source group. -/
def sumLinear (r : ℕ) : (Fin (r + 1) → ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑ k, x k
  map_add' x y := Finset.sum_add_distrib
  map_smul' c x := by simp [Finset.mul_sum]

/-- A source with `r+1` copies contributes exactly `r` inherited directions. -/
theorem inherited_dimension (r : ℕ) : Module.finrank ℂ (LinearMap.ker (sumLinear r)) = r := by
  have hsurj : Function.Surjective (sumLinear r) := by
    intro z
    refine ⟨Pi.single 0 z, ?_⟩
    simp [sumLinear]
  have h := (sumLinear r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at h
  omega

end PolynomialGeometry.Copies

end
end

/-! ## PolynomialGeometry.CopyEquivalence -/

section

/-!
# An explicit unitary equivalence for repeated copies

The equivalence is bundled as a complex linear equivalence and its
Hermitian-form identity. It does not depend on arbitrary choices of bases
within the inherited spaces.
-/

noncomputable section
open Matrix
open scoped BigOperators

namespace PolynomialGeometry.CopyEquivalence
open Copies

variable {ι : Type*} [Fintype ι]

def inheritedSpace (m : ι → ℕ) : Submodule ℂ (CopyIndex m → ℂ) where
  carrier := {x | groupReduce m x = 0}
  zero_mem' := by ext j; simp [groupReduce]
  add_mem' hx hy := by
    change groupReduce m (_ + _) = 0
    rw [groupReduce_add, hx, hy, add_zero]
  smul_mem' c x hx := by
    ext j
    have h := congrFun hx j
    simp only [groupReduce, Pi.zero_apply] at h ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc, h, mul_zero]

def zeroOutputSpace (m : ι → ℕ) (b : ι → ℂ) : Submodule ℂ (CopyIndex m → ℂ) where
  carrier := {x | star (groupLift m b) ⬝ᵥ x = 0}
  zero_mem' := dotProduct_zero _
  add_mem' hx hy := by
    change star (groupLift m b) ⬝ᵥ (_ + _) = 0
    rw [dotProduct_add, hx, hy, add_zero]
  smul_mem' c x hx := by
    change star (groupLift m b) ⬝ᵥ (c • x) = 0
    rw [dotProduct_smul, hx, smul_zero]

def copyCoordinateEquiv (d : ℕ) (m : Fin (d + 1) → ℕ)
    (b : Fin (d + 1) → ℂ) (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) :
    ((Fin d → ℂ) × inheritedSpace m) ≃ₗ[ℂ] zeroOutputSpace m b where
  toFun x := ⟨groupLift m (Q *ᵥ x.1) + x.2.1,
    copy_coordinates_zero_output d m b Q hbQ x.1 x.2.1 x.2.2⟩
  invFun x := (Qᴴ *ᵥ groupReduce m x.1, ⟨groupResidual m x.1,
    groupResidual_reduce_zero m x.1⟩)
  left_inv x := by
    have hx : groupReduce m x.2.1 = 0 := x.2.2
    apply Prod.ext
    · simp only [groupReduce_add, groupReduce_groupLift, hx, add_zero,
        Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
    · apply Subtype.ext
      simp only [groupResidual, groupReduce_add, groupReduce_groupLift,
        hx, add_zero]
      abel
  right_inv x := by
    apply Subtype.ext
    change groupLift m (Q *ᵥ (Qᴴ *ᵥ groupReduce m x.1)) + groupResidual m x.1 = x.1
    have hx : star (groupLift m b) ⬝ᵥ x.1 = 0 := x.2
    rw [grouped_coordinate_reconstruction d b Q hb hQ hbQ _
      (by simpa only [groupLift_adjoint] using hx)]
    exact (copy_orthogonal_decomposition m x.1).symm
  map_add' x y := by
    apply Subtype.ext
    change groupLift m (Q *ᵥ (x.1 + y.1)) + (x.2.1 + y.2.1) = _
    rw [Matrix.mulVec_add, groupLift_add]
    change (groupLift m (Q *ᵥ x.1) + groupLift m (Q *ᵥ y.1)) + (x.2.1 + y.2.1) =
      (groupLift m (Q *ᵥ x.1) + x.2.1) + (groupLift m (Q *ᵥ y.1) + y.2.1)
    abel
  map_smul' c x := by
    apply Subtype.ext
    change groupLift m (Q *ᵥ (c • x.1)) + c • x.2.1 = _
    rw [Matrix.mulVec_smul, groupLift_smul, ← smul_add]
    rfl

/-- The constructed linear equivalence is unitary for the usual complex
Euclidean Hermitian forms and their orthogonal sum. -/
theorem copyCoordinateEquiv_unitary (d : ℕ) (m : Fin (d + 1) → ℕ)
    (b : Fin (d + 1) → ℂ) (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (x y : (Fin d → ℂ) × inheritedSpace m) :
    star (copyCoordinateEquiv d m b Q hb hQ hbQ x).1 ⬝ᵥ
        (copyCoordinateEquiv d m b Q hb hQ hbQ y).1 =
      star x.1 ⬝ᵥ y.1 + star x.2.1 ⬝ᵥ y.2.1 :=
  copy_coordinates_isometry d m Q hQ x.1 y.1 x.2.1 y.2.1 x.2.2 y.2.2

/-- Under this same unitary equivalence the operator is exactly the
grouped compression plus the inherited scalar action. -/
theorem copyCoordinateEquiv_block_action (d : ℕ) (m : Fin (d + 1) → ℕ)
    (α b : Fin (d + 1) → ℂ) (Q : Matrix (Fin (d + 1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (x : (Fin d → ℂ) × inheritedSpace m) :
    copyZeroAction m α b (copyCoordinateEquiv d m b Q hb hQ hbQ x).1 =
      (copyCoordinateEquiv d m b Q hb hQ hbQ
        ((Qᴴ * diagonal α * Q) *ᵥ x.1,
          ⟨copyAction m α x.2.1, inherited_invariant m α x.2.1 x.2.2⟩)).1 :=
  copy_compression_block_action d m α b Q hb hQ hbQ x.1 x.2.1 x.2.2

end PolynomialGeometry.CopyEquivalence

end
end

/-! ## PolynomialGeometry -/

/-! ## SchoenbergStarter.RegularPolygon -/

section

open Polynomial
open scoped BigOperators
namespace WeightedRadius

/-- All m distinct m-th roots of unity, with their common characteristic polynomial. -/
theorem center_nodes {m : ℕ} (hm : 0 < m) :
    ∃ z : Fin m → ℂ, Function.Injective z ∧ (∀ i, ‖z i‖ = 1) ∧
      (∏ i, (X - C (z i))) = X ^ m - 1 := by
  classical
  let P : ℂ[X] := X ^ m - C 1
  have hmo : P.Monic := monic_X_pow_sub_C _ hm.ne'
  have hd : P.natDegree = m := natDegree_X_pow_sub_C
  have hsp : P.Splits (RingHom.id ℂ) := IsAlgClosed.splits _
  have hnd : P.roots.Nodup :=
    nodup_roots (separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero)
  let s := P.roots.toFinset
  have hc : s.card = m := (Multiset.toFinset_card_of_nodup hnd).trans
    ((splits_iff_card_roots.mp hsp).trans hd)
  let e : Fin m ≃ ↥s := (s.equivFinOfCardEq hc).symm
  let z : Fin m → ℂ := fun i => (e i).val
  refine ⟨z, fun i j hij => e.injective (Subtype.ext hij), ?_, ?_⟩
  · intro i
    have hi : P.IsRoot (z i) := (mem_roots hmo.ne_zero).mp
      (Multiset.mem_toFinset.mp (e i).property)
    have hp : (z i)^m = 1 := sub_eq_zero.mp (by simpa [P, Polynomial.IsRoot] using hi)
    have hq : ‖z i‖ ^ m = (1:ℝ) ^ m := by simpa using congrArg norm hp
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp hq
  · change (∏ i, (fun x : s => X - C (x : ℂ)) (e i)) = _
    trans ∏ r ∈ s, (X - C r)
    · exact (e.prod_comp (fun x : s => X - C (x : ℂ))).trans (Finset.prod_coe_sort s (fun r : ℂ => (X : ℂ[X]) - C r))
    have hprod := eq_prod_roots_of_monic_of_splits_id hmo hsp
    change (s.val.map _).prod = _
    rw [show s.val = P.roots from (Multiset.toFinset_val _).trans hnd.dedup]
    simpa [P] using hprod.symm

end WeightedRadius

end

/-! ## SchoenbergStarter.CubicCheck -/

section

/-! A strict nonzero test for the distance correction, computed from the
polynomial and its derivative rather than supplied roots or multiplicities. -/

noncomputable section
open Polynomial
open scoped BigOperators

namespace SchoenbergStarter

theorem cubic_correction_check :
    let p : ℂ[X] := X ^ 3 - 1
    let r := p.derivative.roots.filter (fun w => p.eval w ≠ 0)
    r = Multiset.replicate 2 0 ∧
      correction (fun a : ↥p.roots.toFinset => (a : ℂ)) r = 1 := by
  classical
  let p : ℂ[X] := X ^ 3 - 1
  change p.derivative.roots.filter _ = _ ∧ correction _ (p.derivative.roots.filter _) = 1
  have hp : p ≠ 0 := by
    simpa [p] using (monic_X_pow_sub_C (1 : ℂ) (by decide : (3:ℕ) ≠ 0)).ne_zero
  have hder : p.derivative = C (3 : ℂ) * X ^ 2 := by
    simp only [p, derivative_sub, derivative_one, sub_zero, derivative_X_pow]
    norm_num
  have hroot : p.derivative.roots = Multiset.replicate 2 0 := by
    rw [hder, roots_C_mul _ (by norm_num), roots_X_pow, Multiset.nsmul_singleton]
  have hg : p.derivative.roots.filter (fun w => p.eval w ≠ 0) = Multiset.replicate 2 0 := by
    rw [hroot]
    simp [p, Multiset.replicate_succ]
  refine ⟨hg, ?_⟩
  rw [hg]
  have h1 : (1 : ℂ) ∈ p.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hp]
    simp [p, Polynomial.IsRoot]
  letI : Nonempty ↥p.roots.toFinset := ⟨⟨1, h1⟩⟩
  have hnorm (a : ↥p.roots.toFinset) : Complex.normSq (a : ℂ) = 1 := by
    have ha := (mem_roots hp).mp (Multiset.mem_toFinset.mp a.property)
    have hpowa : (a : ℂ)^3 = 1 := sub_eq_zero.mp (by simpa [p, Polynomial.IsRoot] using ha)
    have hn : ‖(a : ℂ)‖ ^ 3 = (1 : ℝ)^3 := by simpa using congrArg norm hpowa
    rw [Complex.normSq_eq_norm_sq, (pow_left_inj₀ (norm_nonneg _) zero_le_one
      (by decide : (3:ℕ) ≠ 0)).mp hn, one_pow]
  have hnear : Schoenberg.nearestSum 1 (fun a : ↥p.roots.toFinset => Complex.normSq (a : ℂ)) = 1 := by
    obtain ⟨s, hs, he, _⟩ := Schoenberg.nearestSum_spec 1
      (fun a : ↥p.roots.toFinset => Complex.normSq (a : ℂ)) Fintype.card_pos
    simpa [hnorm, hs] using he
  simpa [correction, Multiset.replicate_succ] using hnear

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.RadialPolynomial -/

section

/-! The radial remainder estimate for an actual multiple critical point of a polynomial. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry

namespace SchoenbergStarter

private theorem root_support_nonempty (p : ℂ[X]) (hn : 0 < p.natDegree) :
    Nonempty ↥p.roots.toFinset := by
  have hr : p.roots ≠ 0 := fun h => by simp [← card_roots_complex p, h] at hn
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hr
  exact ⟨⟨z, Multiset.mem_toFinset.mpr hz⟩⟩

/-- Least root multiplicity divided by the degree, over the distinct roots of p. -/
def minimumRelativeMultiplicity (p : ℂ[X]) (hn : 0 < p.natDegree) : ℝ := by
  letI := root_support_nonempty p hn
  exact radialMin (fun z : ↥p.roots.toFinset => (p.roots.count (z : ℂ) : ℝ) / p.natDegree)

/-- Distance from w to a nearest root of p. -/
def nearestRootDistance (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) : ℝ := by
  letI := root_support_nonempty p hn
  exact radialMin (fun z : ↥p.roots.toFinset => ‖(z : ℂ) - w‖)

/-- Distance from w to a farthest root of p. -/
def farthestRootDistance (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) : ℝ := by
  letI := root_support_nonempty p hn
  exact radialMax (fun z : ↥p.roots.toFinset => ‖(z : ℂ) - w‖)

/-- Once the multiplicity correction is subtracted from the classical deficit,
each multiple genuine critical position contributes a radial lower bound. -/
theorem polynomial_radial_gap (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (w : ℂ)
    (hw : p.eval w ≠ 0) (hr : 2 ≤ p.derivative.rootMultiplicity w) :
    let hd : 0 < p.natDegree := by omega
    let dmin := nearestRootDistance p hd w
    let dmax := farthestRootDistance p hd w
    minimumRelativeMultiplicity p hd * (dmin / dmax) ^ 4 * (dmax ^ 2 - dmin ^ 2) ≤
      polynomialDeficit p - polynomialCorrection p := by
  classical
  dsimp only
  have hd : 0 < p.natDegree := by omega
  letI := root_support_nonempty p hd
  obtain ⟨d, e, hm, htotal, hp⟩ := exists_root_enumeration p hd
  let α (i : Fin (d+1)) : ℂ := e i
  let m (i : Fin (d+1)) := p.roots.count (α i)
  let q := Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))
  let c := rootCentroid p
  change ∀ i, 0 < m i at hm
  change ∑ i, m i = p.natDegree at htotal
  change p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ α m at hp
  have hα : Function.Injective α := Subtype.val_injective.comp e.injective
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hn
  have ha := leadingCoeff_ne_zero.mpr hp0
  have hc : c = ∑ i, (rootWeight m i : ℂ) * α i :=
    (congrArg rootCentroid hp).trans (source_centroid α m _ ha)
  have hs := sum_rootWeight m hm
  have hc0 : ∑ i, (rootWeight m i : ℂ) * (α i - c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← hc, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul, sub_self]
  have hg := genuine_derivative_roots_eq α hα m hm p.leadingCoeff ha
  have hΔ := polynomial_deficit_eq α m hm p.leadingCoeff ha c
  have hv := source_variance α m p.leadingCoeff ha
  dsimp only at hg hΔ hv
  rw [← hp] at hg hΔ hv
  have hsep (i : Fin (d+1)) : w ≠ α i := by
    intro hwi
    exact hw <| hwi ▸ isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e i).property)
  have horder : 2 ≤ q.roots.count w := by
    change 2 ≤ (Source.numerator _ _ _).roots.count w
    rw [← hg, Multiset.count_filter_of_pos (p := fun z => p.eval z ≠ 0) (a := w) hw, Polynomial.count_roots]
    exact hr
  have hbound := grouped_radial_gap α (rootWeight m) (rootWeight_pos m hm) hs c hc0 w hsep horder
  have hcorr : polynomialCorrection p = correction α q.roots := by
    calc
      _ = correction α (genuineCriticalRoots p) :=
        (correction_equiv e (fun z : ↥p.roots.toFinset => (z : ℂ)) (genuineCriticalRoots p)).symm
      _ = _ := congrArg (correction α) hg
  have hmass (i : Fin (d+1)) : rootWeight m i = (p.roots.count (e i : ℂ) : ℝ) / p.natDegree := by
    rw [rootWeight, htotal]
  have hfactor :
      radialFactor (rootWeight m) (fun i => Complex.normSq (α i-w)) =
      minimumRelativeMultiplicity p hd *
        (nearestRootDistance p hd w / farthestRootDistance p hd w)^4 *
        (farthestRootDistance p hd w ^ 2 - nearestRootDistance p hd w ^ 2) := by
    rw [show rootWeight m = (fun i => (p.roots.count (e i : ℂ) : ℝ) / p.natDegree) from funext hmass]
    have heq := radialFactor_equiv e
      (fun z : ↥p.roots.toFinset => (p.roots.count (z : ℂ) : ℝ) / p.natDegree)
      (fun z : ↥p.roots.toFinset => Complex.normSq ((z : ℂ)-w))
    exact heq.trans (radialFactor_normSq _ (fun z : ↥p.roots.toFinset => (z : ℂ)) w)
  rw [← hfactor, hcorr]
  apply le_sub_iff_add_le.mpr
  rw [add_comm]
  refine hbound.trans_eq ?_
  unfold polynomialDeficit
  rw [hv]
  exact hΔ.symm


/-- If the nearest and farthest roots have different radii, the corrected
inequality is strict at every genuine critical point of order at least two. -/
theorem polynomial_strict_of_radial_spread (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (w : ℂ)
    (hw : p.eval w ≠ 0) (hr : 2 ≤ p.derivative.rootMultiplicity w)
    (hspread : nearestRootDistance p (by omega) w < farthestRootDistance p (by omega) w) :
    polynomialCorrection p < polynomialDeficit p := by
  classical
  have hd : 0 < p.natDegree := by omega
  letI := root_support_nonempty p hd
  have hm : 0 < minimumRelativeMultiplicity p hd := by
    apply radialMin_pos
    intro z
    exact div_pos (by exact_mod_cast (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp z.property)))
      (by exact_mod_cast hd)
  have hmin : 0 < nearestRootDistance p hd w := by
    apply radialMin_pos
    intro z
    apply norm_pos_iff.mpr ∘ sub_ne_zero.mpr
    intro hzw
    exact hw (hzw ▸ isRoot_of_mem_roots (Multiset.mem_toFinset.mp z.property))
  have hmax := hmin.trans hspread
  have hpow : nearestRootDistance p hd w ^ 2 < farthestRootDistance p hd w ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hspread) (add_pos hmin hmax)]
  have hpositive := mul_pos (mul_pos hm (pow_pos (div_pos hmin hmax) 4)) (sub_pos.mpr hpow)
  exact sub_pos.mp (hpositive.trans_le (polynomial_radial_gap p hn w hw hr))

/-- At corrected equality, every polynomial root has the same distance from
each multiple genuine critical point. -/
theorem polynomial_roots_equidistant_of_equality (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (w : ℂ) (hw : p.eval w ≠ 0) (hr : 2 ≤ p.derivative.rootMultiplicity w)
    (heq : polynomialDeficit p = polynomialCorrection p) {z : ℂ} (hz : z ∈ p.roots) :
    ‖z - w‖ = nearestRootDistance p (by omega) w := by
  classical
  have hd : 0 < p.natDegree := by omega
  letI := root_support_nonempty p hd
  have hlow := radialMin_le (fun x : ↥p.roots.toFinset => ‖(x : ℂ) - w‖)
    ⟨z, Multiset.mem_toFinset.mpr hz⟩
  have hhigh := le_radialMax (fun x : ↥p.roots.toFinset => ‖(x : ℂ) - w‖)
    ⟨z, Multiset.mem_toFinset.mpr hz⟩
  have hsame : farthestRootDistance p hd w ≤ nearestRootDistance p hd w := by
    apply le_of_not_gt
    intro hspread
    exact (polynomial_strict_of_radial_spread p hn w hw hr hspread).ne heq.symm
  exact le_antisymm (hhigh.trans hsame) hlow

end SchoenbergStarter

end
end

/-! ## SchoenbergStarter.BoundaryDefinitions -/

section

/-! Polynomial factors in the boundary construction of Proposition 5.2. -/
noncomputable section
open Polynomial
open scoped BigOperators

namespace SchoenbergStarter.Boundary

/-- The remaining factor of degree `m`, with constant coefficient one. -/
def trinomial (m k : ℕ) : ℂ[X] := 1 - X + C (k : ℂ) * X ^ m

/-- Polynomial form of the boundary factor `(1-X^m)^k/(1-X)` for positive `m` and `k`. -/
def boundaryFactor (m k : ℕ) : ℂ[X] :=
  (∑ j ∈ Finset.range m, X ^ j) * (1 - X ^ m) ^ (k - 1)

end SchoenbergStarter.Boundary

end
end

/-! ## SchoenbergStarter.BoundaryExpansion -/

section

/-! The origin jet of the boundary polynomial uses only identities in ℂ[X]. -/
noncomputable section
open Polynomial
open scoped BigOperators

namespace SchoenbergStarter.Boundary

/-- Multiplying the geometric sum by its denominator recovers the prescribed power. -/
theorem boundaryFactor_spec (m k : ℕ) (hk : 0 < k) :
    (1 - X) * boundaryFactor m k = (1 - X ^ m) ^ k := by
  have hsum : (1 - X) * (∑ j ∈ Finset.range m, (X : ℂ[X]) ^ j) = 1 - X ^ m := by
    exact mul_neg_geom_sum X m
  unfold boundaryFactor
  rw [← mul_assoc, hsum, ← pow_succ']
  congr 1
  omega

theorem boundaryFactor_eval_zero (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    (boundaryFactor m k).eval 0 = 1 := by
  have h := congrArg (Polynomial.eval (0 : ℂ)) (boundaryFactor_spec m k (by omega))
  simpa [zero_pow (by omega : m ≠ 0)] using h

/-- Taylor expansion in a polynomial argument, retaining an exact polynomial remainder. -/
private theorem binomial_first_order (Y : ℂ[X]) (k : ℕ) :
    ∃ Q : ℂ[X], (1 - Y)^k = 1 - C (k : ℂ) * Y + Y^2 * Q := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Q * (1 - Y) + C (k : ℂ), ?_⟩
    rw [pow_succ, hQ]
    push_cast
    simp only [map_add, map_one]
    ring

/-- The product equals 1 + k X^(m+1) modulo X^(m+2). -/
theorem trinomial_product_jet (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    X^(m+2) ∣ trinomial m k * boundaryFactor m k - 1 - C (k : ℂ) * X^(m+1) := by
  obtain ⟨Q, hQ⟩ := binomial_first_order (X^m) k
  let L : ℂ[X] := -C (k : ℂ) + X^m * Q
  have hspec := boundaryFactor_spec m k (by omega)
  have hx : (X : ℂ[X])^2 * X^(m-2) = X^m := by
    rw [← pow_add, show 2 + (m-2) = m by omega]
  have hpoly : (1-X) * boundaryFactor m k = 1 + X^2 * X^(m-2) * L := by
    rw [hx, hspec, hQ]
    dsimp only [L]
    ring
  let V : ℂ[X] := (1+X) * X^(m-2) * L + boundaryFactor m k
  have hsmall : boundaryFactor m k - 1 - X = X^2 * V := by
    dsimp only [V]
    linear_combination (1+X) * hpoly
  have hpow : ((X : ℂ[X])^m)^2 = X^m * X^2 * X^(m-2) := by
    rw [sq, mul_assoc, hx]
  refine ⟨X^(m-2) * Q + C (k : ℂ) * V, ?_⟩
  calc
    _ = (X^m)^2 * Q + C (k : ℂ) * X^m * (boundaryFactor m k - 1 - X) := by
      rw [trinomial, add_mul, hspec, hQ, pow_succ (X : ℂ[X]) m]
      ring
    _ = _ := by rw [hsmall, hpow, pow_add]; ring

/-- The product is one through degree m. -/
theorem trinomial_product_dvd (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    X^(m+1) ∣ trinomial m k * boundaryFactor m k - 1 := by
  obtain ⟨Q, hQ⟩ := trinomial_product_jet m k hm hk
  refine ⟨C (k : ℂ) + X * Q, ?_⟩
  rw [pow_succ (X : ℂ[X]) (m+1)] at hQ
  linear_combination hQ

/-- The first nonconstant coefficient equals the multiplicity parameter k. -/
theorem trinomial_product_lead (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    (trinomial m k * boundaryFactor m k).coeff (m+1) = (k : ℂ) := by
  have h := X_pow_dvd_iff.mp (trinomial_product_jet m k hm hk) (m+1) (by omega)
  simpa [coeff_sub, coeff_one, coeff_C_mul_X_pow, sub_eq_zero] using h

end SchoenbergStarter.Boundary

end
end

/-! ## SchoenbergStarter.BoundaryTrinomial -/

section

/-! The nonboundary factor in Proposition 5.2 has exactly m simple roots, all
strictly inside the unit disk. -/
open Polynomial

namespace SchoenbergStarter.Boundary

@[simp] theorem trinomial_eval_zero (m k : ℕ) (hm : 2 ≤ m) :
    (trinomial m k).eval 0 = 1 := by
  simp [trinomial, show m ≠ 0 by omega]

theorem trinomial_natDegree (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    (trinomial m k).natDegree = m := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hhigh : (C (k : ℂ) * X ^ m).natDegree = m := by
    exact natDegree_C_mul_X_pow m (k : ℂ) hk0
  have hlow : (1 - X : ℂ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simp)
  unfold trinomial
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega : (1-X : ℂ[X]).natDegree <
    (C (k : ℂ) * X ^ m).natDegree), hhigh]

private theorem trinomial_equation {m k : ℕ} {z : ℂ} (hz : (trinomial m k).IsRoot z) :
    (k : ℂ) * z^m = z - 1 := by
  have he : 1-z+(k : ℂ)*z^m = 0 := by simpa [trinomial, IsRoot] using hz
  linear_combination he

private theorem trinomial_root_norm_lt_one {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k)
    {z : ℂ} (hz : (trinomial m k).IsRoot z) : ‖z‖ < 1 := by
  by_contra! hnorm
  have hpower : ‖z‖ ≤ ‖z‖ ^ m := by
    simpa only [pow_one] using (pow_le_pow_right₀ hnorm (show 1 ≤ m by omega))
  have hle : (k : ℝ) * ‖z‖ ^ m ≤ ‖z‖ + 1 := by
    calc
      _ = ‖(k : ℂ) * z^m‖ := by rw [norm_mul, norm_pow, Complex.norm_natCast]
      _ = ‖z - 1‖ := congrArg norm (trinomial_equation hz)
      _ ≤ _ := by simpa using (norm_sub_le z (1 : ℂ))
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right hkr (pow_nonneg (norm_nonneg z) m)]

private theorem trinomial_derivative_ne_zero {m k : ℕ} (hm : 2 ≤ m) (hk : 3 ≤ k)
    {z : ℂ} (hz : (trinomial m k).IsRoot z) : ¬ (trinomial m k).derivative.IsRoot z := by
  intro hd
  have hin := trinomial_root_norm_lt_one hm hk hz
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  have hroot := trinomial_equation hz
  rw [pow_succ] at hroot
  have hder : -1+(k : ℂ)*((n+1 : ℕ) : ℂ)*z^n = 0 := by
    simpa [trinomial, IsRoot, derivative_C_mul_X_pow, mul_assoc] using hd
  have hmul : (n : ℂ) * z = ((n+1 : ℕ) : ℂ) := by
    push_cast at hder ⊢
    linear_combination z * hder - ((n : ℂ) + 1) * hroot
  have hbad := congrArg norm hmul
  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_succ] at hbad
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hin.le)]

/-- The m roots are distinct, each has multiplicity one and modulus less than one. -/
theorem trinomial_root_geometry (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) :
    (trinomial m k).roots.toFinset.card = m ∧
    ∀ z : ℂ, (trinomial m k).IsRoot z →
      ‖z‖ < 1 ∧ (trinomial m k).rootMultiplicity z = 1 := by
  classical
  let A := trinomial m k
  have hdeg : A.natDegree = m := trinomial_natDegree m k hm hk
  have hA : A ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg; omega
  have hgeom (z : ℂ) (hz : A.IsRoot z) : ‖z‖ < 1 ∧ A.rootMultiplicity z = 1 := by
    refine ⟨trinomial_root_norm_lt_one hm hk hz, ?_⟩
    have hpos : 0 < A.rootMultiplicity z := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr ((mem_roots hA).mpr hz)
    have hle : A.rootMultiplicity z ≤ 1 := by
      by_contra! h
      exact trinomial_derivative_ne_zero hm hk hz ((one_lt_rootMultiplicity_iff_isRoot hA).mp h).2
    omega
  refine ⟨?_, hgeom⟩
  have hnodup : A.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_cases hz : z ∈ A.roots
    · rw [count_roots, (hgeom z ((mem_roots hA).mp hz)).2]
    · simp [Multiset.count_eq_zero.mpr hz]
  exact (Multiset.toFinset_card_of_nodup hnodup).trans ((splits_iff_card_roots.mp (IsAlgClosed.splits A)).trans hdeg)

end SchoenbergStarter.Boundary

end

/-! ## SchoenbergStarter.BoundaryUniqueness -/

section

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

end

/-! ## SchoenbergStarter.BoundaryPrescribed -/

section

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

end
end

/-! ## SchoenbergStarter.BoundarySupport -/

section

/-! Multiplicities prescribed by the boundary factor of Proposition 5.2. -/
noncomputable section
open Polynomial

namespace SchoenbergStarter.Boundary

private theorem one_sub_X_pow_order (m : ℕ) (hm : 0 < m) (z : ℂ) :
    (1 - X ^ m : ℂ[X]).rootMultiplicity z = if z ^ m = 1 then 1 else 0 := by
  classical
  let p := (X ^ m - C (1 : ℂ) : ℂ[X])
  have hp : p ≠ 0 := (monic_X_pow_sub_C (1 : ℂ) hm.ne').ne_zero
  have hneg : (1 - X ^ m : ℂ[X]) = -p := by simp [p]
  rw [hneg, ← count_roots, roots_neg, count_roots]
  by_cases hz : z ^ m = 1
  · rw [if_pos hz]
    have hsep : p.Separable := separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hm.ne') one_ne_zero
    have hroot : p.IsRoot z := by simp [p, IsRoot, hz]
    exact Nat.le_antisymm (rootMultiplicity_le_one_of_separable hsep z)
      ((rootMultiplicity_pos hp).mpr hroot)
  · rw [if_neg hz]
    exact rootMultiplicity_eq_zero (by simpa [p, IsRoot, sub_eq_zero] using hz)

/-- The boundary factor has multiplicity (k−1) at one, multiplicity k at every
other m-th root of unity and no zeros elsewhere. -/
theorem boundaryFactor_rootMultiplicity (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) (z : ℂ) :
    (boundaryFactor m k).rootMultiplicity z =
      if z = 1 then k-1 else if z^m = 1 then k else 0 := by
  classical
  let B := boundaryFactor m k
  have hB : (1-X)*B = (1-X^m)^k := boundaryFactor_spec m k (by omega)
  change B.rootMultiplicity z = _
  have hm0 : m ≠ 0 := by omega
  have hbase : (1-X^m : ℂ[X]) ≠ 0 := by
    intro h
    have hv := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [hm0] at hv
  have hprod : (1-X)*B ≠ 0 := hB ▸ pow_ne_zero _ hbase
  have h := congrArg (fun p : ℂ[X] => p.rootMultiplicity z) hB
  change ((1-X)*B).rootMultiplicity z = ((1-X^m)^k : ℂ[X]).rootMultiplicity z at h
  rw [rootMultiplicity_mul hprod, ← count_roots ((1-X^m)^k : ℂ[X]), roots_pow,
    Multiset.count_nsmul, count_roots, one_sub_X_pow_order m (by omega)] at h
  have hlin : (1-X : ℂ[X]).rootMultiplicity z = if z = 1 then 1 else 0 := by
    simpa only [pow_one] using one_sub_X_pow_order 1 Nat.zero_lt_one z
  rw [hlin] at h
  by_cases h1 : z = 1
  · subst z
    simp at h ⊢
    omega
  · by_cases hu : z^m = 1 <;> simpa [h1, hu] using h

end SchoenbergStarter.Boundary

end
end

/-! ## SchoenbergStarter.CriticalCenter -/

section

/-! Multiple genuine critical positions at corrected equality have one common centre. -/
open scoped BigOperators
open Polynomial PolynomialGeometry

namespace SchoenbergStarter

/-- At equality every multiple genuine critical position equals the root centroid,
where each root is counted with its original polynomial multiplicity. -/
theorem multiple_position_eq_centroid (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (w : ℂ) (hw : p.eval w ≠ 0) (hr : 2 ≤ p.derivative.rootMultiplicity w)
    (heq : polynomialDeficit p = polynomialCorrection p) : w = rootCentroid p := by
  classical
  obtain ⟨d,e,hm,_,hp⟩ := exists_root_enumeration p (by omega)
  let α : Fin (d+1) → ℂ := fun i => e i
  let m : Fin (d+1) → ℕ := fun i => p.roots.count (α i)
  have hmem (i) : α i ∈ p.roots := Multiset.mem_toFinset.mp (e i).property
  have ha : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hn)
  have hsep (i) : w ≠ α i := fun h => hw (h ▸ isRoot_of_mem_roots (hmem i))
  have hg := genuine_derivative_roots_eq α (Subtype.val_injective.comp e.injective)
    m hm p.leadingCoeff ha
  dsimp only at hg
  change p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ α m at hp
  rw [← hp] at hg
  have hpos : w ∈ p.derivative.roots := Multiset.count_pos.mp (by rw [count_roots]; omega)
  have hq := hg ▸ (Multiset.mem_filter.mpr ⟨hpos, hw⟩ : w ∈ p.derivative.roots.filter (fun z => p.eval z ≠ 0))
  have hequid (i) := polynomial_roots_equidistant_of_equality p hn w hw hr heq (hmem i)
  exact (equidistant_root_is_barycenter α (rootWeight m) (sum_rootWeight m hm) w hsep hq
    (fun i => (hequid i).trans (hequid 0).symm)).trans
    ((congrArg rootCentroid hp).trans (source_centroid α m p.leadingCoeff ha)).symm

/-- Two distinct multiple critical positions away from the roots force strict
inequality, without needing to locate the roots of the polynomial. -/
theorem polynomial_strict_of_two_multiple_positions (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (u v : ℂ) (hu : p.eval u ≠ 0) (hv : p.eval v ≠ 0)
    (hmu : 2 ≤ p.derivative.rootMultiplicity u) (hmv : 2 ≤ p.derivative.rootMultiplicity v)
    (huv : u ≠ v) : polynomialCorrection p < polynomialDeficit p := by
  apply (polynomial_corrected_schoenberg p hn).lt_of_ne
  intro he
  exact huv ((multiple_position_eq_centroid p hn u hu hmu he.symm).trans
    (multiple_position_eq_centroid p hn v hv hmv he.symm).symm)

end SchoenbergStarter

end

/-! ## SchoenbergStarter -/

section

/-! # Reused ingredients for the Schoenberg equality paper

The project proves the equality classification and both boundary propositions.
See README.md for the paper correspondence and build instructions. -/

-- The derivative splits into the genuine numerator and the inherited root factors.


-- A distinct source of nonzero weight is not a root of the grouped numerator.


-- The normalized numerator is monic of degree one less than the number of sources.


-- A zero of order at least r gives the first r vanishing reciprocal moments.


-- Integer multiplicities give the polynomial and its cleared logarithmic derivative.


-- Off the sources this is the identity for the ordinary logarithmic derivative.


-- The positive-weight grouped numerator is the characteristic polynomial of the compression.


-- The copy coordinates preserve the Hermitian inner product.


-- The operator splits into grouped compression and inherited scalar modes.


-- The inherited zero-sum space of a group with r+1 copies has dimension r.


-- The normalized regular polygon consists of precisely K distinct roots on the unit circle.


-- Step 1 of the equality paper, with an example whose correction is positive.




-- Step 2: the residual around an individual multiple genuine critical point.





-- Steps 3 and 4, including both converse implications.









-- Proposition 5.2. Reconstruction, the first surviving coefficient, and the roots.








-- Proposition 5.1: counting distinct unit inputs, and attaining the bound in every degree.








-- Polynomial form of the centroid argument used in the quintic example.



-- Geometry and control applications.

end

/-! ## audit.DeadbeatTriangle -/

section

/-! Two samples are necessary and sufficient for the actual stable cubic in the paper. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry
open SchoenbergStarter.Control SchoenbergStarter.ControlTriangle

namespace SchoenbergStarter.Audit

/-- Enumerate the actual roots of X³−1/8 with no separately supplied poles. -/
def stableTrianglePoles : Fin 3 ≃ ↥polePolynomial.roots.toFinset :=
  (polePolynomial.roots.toFinset.equivFinOfCardEq three_stable_poles.1).symm

/-- The actual zero-output feedback state of the stable cubic reaches zero
after two samples for every initial state with zero measured output. At least
one such initial state is still nonzero after one sample. -/
theorem stable_triangle_deadbeat :
    let α := fun i : Fin 3 => (stableTrianglePoles i : ℂ)
    let b := uniformInput 2
    let H := compressionOp b α
    H^2 = 0 ∧ H ≠ 0 ∧
    (∀ x : State 2, output b x = 0 → (outputNullingStep b α)^[2] x = 0) ∧
    ∃ x : State 2, output b x = 0 ∧ outputNullingStep b α x ≠ 0 := by
  let α := fun i : Fin 3 => (stableTrianglePoles i : ℂ)
  let b := uniformInput 2
  let H := compressionOp b α
  have ha : Function.Injective α := Subtype.val_injective.comp stableTrianglePoles.injective
  have hp (i : Fin 3) : α i ^ 3 = 1/8 := by
    have h := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (stableTrianglePoles i).property)
    change polePolynomial.eval (α i) = 0 at h
    simpa [polePolynomial, sub_eq_zero] using h
  obtain ⟨hz, y, hy⟩ := centered_polygon_deadbeat (d := 2) (by decide) α ha (1/8) (by norm_num) hp
  change H^2 = 0 at hz
  have hny : H y ≠ 0 := by simpa [H,b] using hy
  have hb := CompressionDet.normalizedSource_normalized 2 (fun _ => 1) (by simp)
  refine ⟨hz, fun he => hny (by change H = 0 at he; rw [he]; rfl), ?_, y.val, (zero_output_iff b y.val).mpr y.property, ?_⟩
  · intro x hx
    let v : sourcePerp b := ⟨x,(zero_output_iff b x).mp hx⟩
    change (outputNullingStep b α)^[2] v.val = 0
    rw [outputNulling_iterate b α hb, hz]
    rfl
  · change outputNullingStep b α y.val ≠ 0
    rw [show outputNullingStep b α y.val = (H y).val from zero_dynamics_eq_compression b α hb y]
    exact fun hy0 => hny (Subtype.ext hy0)

end SchoenbergStarter.Audit

end
end

/-! ## audit.IsoperimetricTriangle -/

section

/-! The stable regular triangle, before and after doubling the real polynomial root.
The support stays fixed while the corrected Schoenberg gap goes from zero to 9/64. -/
noncomputable section
open Polynomial SchoenbergStarter.ControlTriangle
namespace SchoenbergStarter.Audit.IsoperimetricTriangle

private def vertexPlus : ℂ := ⟨-1/4, Real.sqrt 3/4⟩
private def vertexMinus : ℂ := ⟨-1/4, -(Real.sqrt 3/4)⟩

private theorem vertex_sum : vertexPlus + vertexMinus = -(1/2) := by
  apply Complex.ext <;>
    norm_num [vertexPlus, vertexMinus, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private theorem vertex_product : vertexPlus * vertexMinus = 1/4 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply Complex.ext <;> norm_num [vertexPlus, vertexMinus, Complex.mul_re, Complex.mul_im,
    Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> nlinarith

private theorem projected_roots :
    polePolynomial.roots = (1/2 : ℂ) ::ₘ vertexPlus ::ₘ vertexMinus ::ₘ 0 := by
  let s : Multiset ℂ := (1/2 : ℂ) ::ₘ vertexPlus ::ₘ vertexMinus ::ₘ 0
  have hp : (s.map (fun a => X - C a)).prod = polePolynomial := by
    simp only [s, Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one]
    apply Polynomial.funext
    intro z
    simp only [polePolynomial, eval_sub, eval_C, eval_X, eval_mul, eval_pow]
    linear_combination ((-z + 1/2) * z) * vertex_sum + (z-1/2) * vertex_product
  exact (congrArg Polynomial.roots hp).symm.trans (roots_multiset_prod_X_sub_C s)

private theorem doubled_roots :
    doubledPolynomial.roots = (1/2 : ℂ) ::ₘ (1/2 : ℂ) ::ₘ vertexPlus ::ₘ vertexMinus ::ₘ 0 := by
  have hne : polePolynomial ≠ 0 := by
    intro h
    have hp := congrArg (Polynomial.eval (0:ℂ)) h
    norm_num [polePolynomial] at hp
  rw [doubledPolynomial, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hne), roots_X_sub_C,
    projected_roots]
  rfl

/-- The unchanged support and the equality attained when all three roots are simple. -/
theorem same_support_and_equality :
    doubledPolynomial.roots.toFinset = polePolynomial.roots.toFinset ∧
    polynomialDeficit polePolynomial = polynomialCorrection polePolynomial := by
  constructor
  · classical
    simp [doubled_roots, projected_roots]
  · have hn : polePolynomial.natDegree = 3 := natDegree_X_pow_sub_C
    apply (polynomial_equality_iff _ (by omega)).mpr
    right
    refine ⟨3,1,0,1,1/8, by decide, by decide, by norm_num, by norm_num, ?_⟩
    simp [polePolynomial]

private theorem doubled_degree : doubledPolynomial.natDegree = 4 := by
  rw [← card_roots_complex, doubled_roots]
  simp

private theorem doubled_centroid : rootCentroid doubledPolynomial = 1/8 := by
  rw [rootCentroid,doubled_degree,doubled_roots]
  norm_num [Multiset.sum_cons, vertex_sum]

private theorem doubled_variance : rootVariance doubledPolynomial = 15/64 := by
  rw [rootVariance,doubled_centroid,doubled_roots,doubled_degree]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  norm_num [vertexPlus,vertexMinus,Multiset.sum_cons,Complex.normSq_apply,Complex.div_re,
    Complex.div_im]
  nlinarith

private theorem critical_positions :
    doubledPolynomial.derivative.roots = (1/2 : ℂ) ::ₘ splitPlus ::ₘ splitMinus ::ₘ 0 := by
  have hd : doubledPolynomial.derivative = C 4 * ((X-C (1/2))*splitNumerator) := by
    apply Polynomial.funext
    intro z
    simp [doubledPolynomial,polePolynomial,splitNumerator,derivative_mul,derivative_sub]
    ring
  have hn : splitNumerator ≠ 0 := by
    intro e
    have h := congrArg (eval (0:ℂ)) e
    norm_num [splitNumerator] at h
  rw [hd,roots_C_mul _ (by norm_num : (4:ℂ) ≠ 0),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) hn),roots_X_sub_C,split_roots.1]
  rfl

private theorem width_deficit : polynomialDeficit doubledPolynomial = 9/64 := by
  rw [polynomialDeficit, doubled_degree, doubled_variance, critical_positions, doubled_centroid]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 15 by norm_num)
  norm_num [splitPlus, splitMinus, Multiset.sum_cons, Complex.normSq_apply, Complex.div_re,
    Complex.div_im]
  nlinarith

private theorem doubled_correction : polynomialCorrection doubledPolynomial = 0 := by
  classical
  have hn : doubledPolynomial.derivative.roots.Nodup := by
    rw [critical_positions]
    have h₁ : (1/2:ℂ) ≠ splitPlus := by
      intro e
      have hh := congrArg Complex.re e
      norm_num [splitPlus,Complex.div_re,Complex.normSq_apply] at hh
    have h₂ : (1/2:ℂ) ≠ splitMinus := by
      intro e
      have hh := congrArg Complex.re e
      norm_num [splitMinus,Complex.div_re,Complex.normSq_apply] at hh
    simp [one_div] at h₁ h₂
    simp [Multiset.nodup_cons,h₁,h₂,split_distinct]
  have hgen : (genuineCriticalRoots doubledPolynomial).Nodup :=
    hn.filter _
  unfold polynomialCorrection correction
  apply Finset.sum_eq_zero
  intro w hw
  have hcount := Multiset.nodup_iff_count_le_one.mp hgen w
  rw [Nat.sub_eq_zero_of_le hcount, Schoenberg.nearestSum_zero]

/-- Exact strictness for the very same three pole positions with changed residues. -/
theorem doubled_triangle_strict_gap :
    polynomialCorrection doubledPolynomial = 0 ∧ polynomialDeficit doubledPolynomial = 9/64 ∧
      polynomialDeficit doubledPolynomial - polynomialCorrection doubledPolynomial = 9/64 := by
  simp [width_deficit,doubled_correction]

end SchoenbergStarter.Audit.IsoperimetricTriangle

end
end

/-! ## audit.RadialExample -/

section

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

end
end

/-! ## audit.EqualityExamples -/

section

/-! End-to-end regressions for both geometric families in the polynomial equality classification. -/
noncomputable section
open Polynomial
namespace SchoenbergStarter.Audit

/-- Translated equilateral triangle with radius two, multiplicity two at every
vertex, and leading coefficient seven. -/
theorem shifted_repeated_triangle_equality :
    let p : ℂ[X] := C 7 * ((X - C Complex.I) ^ 3 - C 8) ^ 2
    polynomialDeficit p = polynomialCorrection p := by
  let p : ℂ[X] := C 7 * ((X - C Complex.I) ^ 3 - C 8) ^ 2
  have hn : 2 ≤ p.natDegree := by
    simp [p, natDegree_C_mul (by norm_num : (7 : ℂ) ≠ 0), natDegree_pow, natDegree_sub_C]
  exact (polynomial_equality_iff p hn).mpr
    (Or.inr ⟨3, 2, Complex.I, 7, 8, by decide, by decide, by norm_num, by norm_num, rfl⟩)

/-- Distinct real roots zero and three of unequal multiplicities two and one.
The derivative has one genuine critical position, and its contribution is zero. -/
theorem unequal_real_multiplicities_equality :
    let p : ℂ[X] := X ^ 2 * (X - C 3)
    polynomialDeficit p = polynomialCorrection p ∧ polynomialCorrection p = 0 := by
  classical
  let p : ℂ[X] := X ^ 2 * (X - C 3)
  have hx : (X : ℂ[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  have hl : (X - C (3 : ℂ)) ≠ 0 := X_sub_C_ne_zero _
  have hn : 2 ≤ p.natDegree := by
    simp [p, natDegree_mul hx hl, natDegree_pow]
  have hline : SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ)) := by
    refine ⟨0, 1, one_ne_zero, ?_⟩
    intro z
    have hz := isRoot_of_mem_roots (Multiset.mem_toFinset.mp z.property)
    replace hz : (z : ℂ) = 0 ∨ (z : ℂ) = 3 := by
      simpa [Polynomial.IsRoot, p, mul_eq_zero, sub_eq_zero] using hz
    rcases hz with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨3, by simp [h]⟩
  refine ⟨(polynomial_equality_iff p hn).mpr (Or.inl hline), ?_⟩
  have hd : p.derivative = C 3 * (X * (X - C 2)) := by
    simp [p, derivative_mul, derivative_pow, map_ofNat]
    ring
  have hdroots : p.derivative.roots = {0, 2} := by
    rw [hd, roots_C_mul _ (by norm_num : (3 : ℂ) ≠ 0),
      roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)), roots_X, roots_X_sub_C]
    rfl
  have hg : genuineCriticalRoots p = {2} := by
    unfold genuineCriticalRoots
    rw [hdroots]
    norm_num [p, Multiset.filter_cons]
  change polynomialCorrection p = 0
  unfold polynomialCorrection
  rw [hg]
  simp [correction]

end SchoenbergStarter.Audit

end
end

/-! ## audit.BoundaryExample -/

section

/-! The m = 2, k = 3 polynomial displayed after Proposition 5.2. -/
open Polynomial
open SchoenbergStarter.Boundary

namespace SchoenbergStarter.Audit

/-- The derivative factors into the inherited roots at ±1 and the remaining
critical points 0 (twice) and 3/7. -/
theorem boundary_m2_k3 :
    let p := trinomial 2 3 * boundaryFactor 2 3
    p.derivative = C 3 * X^2 * (X - 1) * (X + 1)^2 * (C 7 * X - C 3) ∧
      p.derivative.rootMultiplicity 0 = 2 := by
  dsimp only
  constructor
  · norm_num [trinomial, boundaryFactor, Finset.sum_range_succ,
      derivative_mul, derivative_pow, derivative_add, derivative_sub, map_ofNat]
    ring
  · exact (prescribed_boundary_factor 2 3 (by decide) (by decide)).2.2.2.1

end SchoenbergStarter.Audit

end

/-! ## audit.QuarticData -/

section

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

end
end

/-! ## audit.QuarticExample -/

section

/-! Section 4. The tie at the nearest roots leaves an exact gap of one. -/
noncomputable section
open Polynomial

namespace SchoenbergStarter.Audit

private theorem support_cases (a : ↥quartic.roots.toFinset) :
    (a : ℂ) = 3 ∨ (a : ℂ) = quarticPlus ∨ (a : ℂ) = quarticMinus := by
  have ha := Multiset.mem_toFinset.mp a.property
  simpa [quartic_roots] using ha

private def nearNode : ↥quartic.roots.toFinset :=
  ⟨quarticPlus, by simp [quartic_roots]⟩

private def farNode : ↥quartic.roots.toFinset :=
  ⟨3, by simp [quartic_roots]⟩

private theorem norms (a : ↥quartic.roots.toFinset) :
    Complex.normSq (a : ℂ) = 3 ∨ Complex.normSq (a : ℂ) = 9 := by
  rcases support_cases a with h | h | h
  · right
    rw [h]
    norm_num
  · exact Or.inl (h ▸ quarticPlus_normSq)
  · exact Or.inl (h ▸ quarticMinus_normSq)

private theorem near_square : Complex.normSq (nearNode : ℂ) = 3 := quarticPlus_normSq

private theorem quartic_pair_distinct : quarticPlus ≠ quarticMinus := by
  intro h
  have hi := congrArg Complex.im h
  change Real.sqrt 2 = -Real.sqrt 2 at hi
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

theorem quartic_correction : polynomialCorrection quartic = 3 := by
  classical
  letI : Nonempty ↥quartic.roots.toFinset := ⟨nearNode⟩
  let d (a : ↥quartic.roots.toFinset) := Complex.normSq (a : ℂ)
  have hd (a) : 3 ≤ d a := by rcases norms a with h | h <;> dsimp [d] <;> linarith
  obtain ⟨s, hs, he, hmin⟩ := Schoenberg.nearestSum_spec 1 d Fintype.card_pos
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
  have hu := hmin {nearNode} (by simp)
  simp only [Finset.sum_singleton] at he hu
  have hnearest : Schoenberg.nearestSum 1 d = 3 :=
    le_antisymm (hu.trans_eq near_square) (he.symm ▸ hd a)
  simpa [polynomialCorrection, quartic_genuine, correction, d] using hnearest

/-- The least relative multiplicity is one quarter, attained at either nearest root.
The nearest and farthest radii at the double genuine position are sqrt(3) and 3. -/
theorem quartic_radial_data (hd : 0 < quartic.natDegree) :
    minimumRelativeMultiplicity quartic hd = 1/4 ∧
      nearestRootDistance quartic hd 0 = Real.sqrt 3 ∧ farthestRootDistance quartic hd 0 = 3 := by
  classical
  letI : Nonempty ↥quartic.roots.toFinset := ⟨nearNode⟩
  let t (a : ↥quartic.roots.toFinset) := (quartic.roots.count (a : ℂ) : ℝ) / quartic.natDegree
  let d (a : ↥quartic.roots.toFinset) := ‖(a : ℂ) - 0‖
  change radialMin t = _ ∧ radialMin d = _ ∧ radialMax d = _
  have hne3 : quarticPlus ≠ (3 : ℂ) := by
    intro he
    have h := quarticPlus_normSq
    rw [he] at h
    norm_num at h
  have hnearweight : t nearNode = 1/4 := by
    change ((quartic.roots.count quarticPlus : ℕ) : ℝ) / quartic.natDegree = _
    norm_num [quartic_degree, quartic_roots, Multiset.count_cons, quartic_pair_distinct, hne3, Ne.symm quartic_pair_distinct, Ne.symm hne3]
  have ht (a : ↥quartic.roots.toFinset) : 1/4 ≤ t a := by
    have ha : (1 : ℕ) ≤ quartic.roots.count (a : ℂ) :=
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp a.property)
    have har : (1 : ℝ) ≤ quartic.roots.count (a : ℂ) := by exact_mod_cast ha
    dsimp only [t]
    rw [quartic_degree]
    exact div_le_div_of_nonneg_right har (by norm_num)
  have hnear : d nearNode = Real.sqrt 3 := by
    change ‖(nearNode : ℂ) - 0‖ = _
    rw [sub_zero, Complex.norm_def, near_square]
  have hfar : d farNode = 3 := by
    change ‖(3 : ℂ) - 0‖ = _
    norm_num
  have hd3 : Real.sqrt 3 ≤ 3 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hb (a : ↥quartic.roots.toFinset) : Real.sqrt 3 ≤ d a ∧ d a ≤ 3 := by
    change Real.sqrt 3 ≤ ‖(a : ℂ) - 0‖ ∧ ‖(a : ℂ) - 0‖ ≤ 3
    rw [sub_zero, Complex.norm_def]
    rcases norms a with h | h
    · rw [h]
      exact ⟨le_rfl,hd3⟩
    · rw [h, show Real.sqrt 9 = 3 by norm_num]
      exact ⟨hd3,le_rfl⟩
  obtain ⟨a, ha⟩ := radialMin_attained t
  obtain ⟨b, hbmin⟩ := radialMin_attained d
  obtain ⟨c, hcmax⟩ := radialMax_attained d
  exact ⟨le_antisymm ((radialMin_le t nearNode).trans_eq hnearweight) (ha.symm ▸ ht a),
    le_antisymm ((radialMin_le d nearNode).trans_eq hnear) (hbmin.symm ▸ (hb b).1),
    le_antisymm (hcmax.symm ▸ (hb c).2) (hfar ▸ le_radialMax d farNode)⟩

/-- Exactly the two distinct nonreal roots attain the minimum distance to zero. -/
theorem quartic_nearest_tie (hd : 0 < quartic.natDegree) :
    quarticPlus ≠ quarticMinus ∧ ∀ z : ℂ,
      (z ∈ quartic.roots ∧ ‖z - 0‖ = nearestRootDistance quartic hd 0) ↔
        z = quarticPlus ∨ z = quarticMinus := by
  refine ⟨quartic_pair_distinct, fun z => ?_⟩
  rw [(quartic_radial_data hd).2.1, sub_zero]
  constructor
  · rintro ⟨hr, hdistance⟩
    rcases support_cases ⟨z, Multiset.mem_toFinset.mpr hr⟩ with h | h | h
    · change z = 3 at h
      rw [h, Complex.norm_ofNat] at hdistance
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨by simp [quartic_roots], (Complex.norm_def _).trans (congrArg Real.sqrt quarticPlus_normSq)⟩
    · exact ⟨by simp [quartic_roots], (Complex.norm_def _).trans (congrArg Real.sqrt quarticMinus_normSq)⟩

/-- The right-hand side of the radial estimate is exactly 1/6 for the quartic. -/
theorem quartic_radial_term (hd : 0 < quartic.natDegree) :
    minimumRelativeMultiplicity quartic hd *
      (nearestRootDistance quartic hd 0 / farthestRootDistance quartic hd 0)^4 *
      (farthestRootDistance quartic hd 0 ^ 2 - nearestRootDistance quartic hd 0 ^ 2) = 1/6 := by
  obtain ⟨ht,hn,hf⟩ := quartic_radial_data hd
  rw [ht, hn, hf, div_pow, show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
    Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
  norm_num

/-- The two closest roots tie, although the corrected inequality is strict. -/
theorem quartic_exact_gap : polynomialDeficit quartic = 4 ∧ polynomialCorrection quartic = 3 ∧
    polynomialDeficit quartic - polynomialCorrection quartic = 1 := by
  rw [quartic_deficit, quartic_correction]
  norm_num

end SchoenbergStarter.Audit

end
end

/-! ## audit.QuinticCrossing -/

section

/-! Section 4: two genuine double critical positions prevent equality. -/
open Polynomial
namespace SchoenbergStarter.Audit

noncomputable def quintic : ℂ[X] := X^5 - C (10/3 : ℂ) * X^3 + C 5 * X

/-- The quintic has five simple roots; its only critical positions are ±1,
both double and outside the root set. -/
theorem quintic_data :
    quintic.natDegree = 5 ∧
    quintic.derivative = C 5 * (X^2 - 1)^2 ∧
    quintic.eval 1 = 8/3 ∧ quintic.eval (-1) = -(8/3) ∧
    quintic.derivative.roots = 2 • ({(1 : ℂ), -1} : Multiset ℂ) ∧
    quintic.roots.toFinset.card = 5 ∧
    ∀ z ∈ quintic.roots, quintic.rootMultiplicity z = 1 := by
  classical
  have hdeg : quintic.natDegree = 5 := by
    unfold quintic
    compute_degree <;> norm_num
  have hp0 : quintic ≠ 0 := fun h => by simp [h] at hdeg
  have hd : quintic.derivative = C 5 * (X^2 - 1)^2 := by
    simp [quintic, derivative_mul, derivative_pow, map_ofNat]
    have hc : (C (10 / 3 : ℂ) : ℂ[X]) * 3 = 10 := by
      rw [← map_ofNat C 3, ← map_mul]
      norm_num [map_ofNat]
    linear_combination -X^2 * hc
  have hplus : quintic.eval 1 = 8/3 := by norm_num [quintic]
  have hminus : quintic.eval (-1) = -(8/3) := by norm_num [quintic]
  have hroots : quintic.derivative.roots = 2 • ({(1 : ℂ), -1} : Multiset ℂ) := by
    rw [hd, roots_C_mul _ (by norm_num : (5 : ℂ) ≠ 0), roots_pow]
    have fac : (X^2 - 1 : ℂ[X]) = (X - C 1) * (X - C (-1)) := by simp; ring
    rw [fac, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C]
    rfl
  have hsimple : ∀ z ∈ quintic.roots, quintic.rootMultiplicity z = 1 := by
    intro z hz
    have hpos : 0 < quintic.rootMultiplicity z := by
      rw [← count_roots]
      exact Multiset.count_pos.mpr hz
    by_contra h
    have hdroot := ((one_lt_rootMultiplicity_iff_isRoot hp0).mp (by omega : 1 < quintic.rootMultiplicity z)).2
    have hd0 : quintic.derivative ≠ 0 := by
      intro he
      have hcard := congrArg Multiset.card hroots
      simp [he] at hcard
    have hz' := (mem_roots hd0).mpr hdroot
    rw [hroots] at hz'
    have hpm : z = 1 ∨ z = -1 := by simpa using hz'
    have he := isRoot_of_mem_roots hz
    rcases hpm with rfl | rfl
    · exact (by norm_num [IsRoot,hplus] : ¬quintic.IsRoot 1) he
    · exact (by norm_num [IsRoot,hminus] : ¬quintic.IsRoot (-1)) he
  have hnodup : quintic.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_cases hz : z ∈ quintic.roots
    · rw [count_roots, hsimple z hz]
    · simp [Multiset.count_eq_zero.mpr hz]
  exact ⟨hdeg, hd, hplus, hminus, hroots, (Multiset.toFinset_card_of_nodup hnodup).trans
    ((splits_iff_card_roots.mp (IsAlgClosed.splits quintic)).trans hdeg), hsimple⟩

/-- The two repeated positions force strictness without computing the roots. -/
theorem quintic_strict : polynomialCorrection quintic < polynomialDeficit quintic := by
  obtain ⟨hdeg, _, hp, hm, hr, _, _⟩ := quintic_data
  apply polynomial_strict_of_two_multiple_positions quintic (by omega) 1 (-1)
    (by rw [hp]; norm_num) (by rw [hm]; norm_num) _ _ (by norm_num)
  all_goals
    rw [← count_roots, hr, Multiset.count_nsmul]
    norm_num

end SchoenbergStarter.Audit

end

/-! ## audit -/

section

/-! Worked polynomial and rational-function examples in the companion project. -/

-- Geometry and control applications.

end

/-! ## Axiom dependencies of the formal results and examples -/

#print axioms PolynomialGeometry.Source.derivative_sourcePolynomial
#print axioms PolynomialGeometry.Source.numerator_ne_zero_at_source
#print axioms PolynomialGeometry.Source.numerator_isMonicOfDegree
#print axioms PolynomialGeometry.Source.moments_vanish_of_numerator_dvd
#print axioms PolynomialGeometry.PolynomialRecovery.integer_source_polynomial
#print axioms PolynomialGeometry.PolynomialRecovery.logarithmic_derivative_of_identity
#print axioms PolynomialGeometry.CompressionDet.positive_weight_compression_charpoly
#print axioms PolynomialGeometry.CopyEquivalence.copyCoordinateEquiv_unitary
#print axioms PolynomialGeometry.CopyEquivalence.copyCoordinateEquiv_block_action
#print axioms PolynomialGeometry.Copies.inherited_dimension
#print axioms WeightedRadius.center_nodes
#print axioms SchoenbergStarter.grouped_corrected_inequality
#print axioms SchoenbergStarter.polynomial_corrected_schoenberg
#print axioms SchoenbergStarter.cubic_correction_check
#print axioms SchoenbergStarter.grouped_radial_gap
#print axioms SchoenbergStarter.polynomial_radial_gap
#print axioms SchoenbergStarter.polynomial_strict_of_radial_spread
#print axioms SchoenbergStarter.polynomial_roots_equidistant_of_equality
#print axioms SchoenbergStarter.simple_equality_line
#print axioms SchoenbergStarter.equidistant_root_is_barycenter
#print axioms SchoenbergStarter.circle_moments_rigidity
#print axioms SchoenbergStarter.single_position_regular
#print axioms SchoenbergStarter.sourceLine_grouped_zero
#print axioms SchoenbergStarter.polygon_polynomial_equality
#print axioms SchoenbergStarter.grouped_equality_iff
#print axioms SchoenbergStarter.polynomial_equality_iff
#print axioms SchoenbergStarter.Boundary.boundaryFactor_spec
#print axioms SchoenbergStarter.Boundary.boundaryFactor_rootMultiplicity
#print axioms SchoenbergStarter.Boundary.normalized_product_derivative_ne_zero
#print axioms SchoenbergStarter.Boundary.normalized_factor_unique
#print axioms SchoenbergStarter.Boundary.trinomial_product_jet
#print axioms SchoenbergStarter.Boundary.trinomial_root_geometry
#print axioms SchoenbergStarter.Boundary.prescribed_boundary_factor
#print axioms SchoenbergStarter.Crossing.disk_boundary_ray
#print axioms SchoenbergStarter.Crossing.rational_boundary_values
#print axioms SchoenbergStarter.Crossing.nonnegative_boundary_set_bound
#print axioms SchoenbergStarter.Crossing.sharp_disk_polynomial
#print axioms SchoenbergStarter.Crossing.boundary_crossing_bound
#print axioms SchoenbergStarter.Crossing.boundary_crossing_attainment
#print axioms SchoenbergStarter.Crossing.sharp_boundary_count
#print axioms SchoenbergStarter.multiple_position_eq_centroid
#print axioms SchoenbergStarter.polynomial_strict_of_two_multiple_positions
#print axioms SchoenbergStarter.Control.centered_polygon_deadbeat
#print axioms SchoenbergStarter.Control.poleAtGain_iff
#print axioms SchoenbergStarter.Control.mem_positiveGainLocations_iff
#print axioms SchoenbergStarter.Control.feedback_denominator_degree
#print axioms SchoenbergStarter.Control.sharp_positive_feedback_count
#print axioms SchoenbergStarter.Control.feedback_gains_three
#print axioms SchoenbergStarter.Control.polynomial_input_realization
#print axioms SchoenbergStarter.Control.outputNulling_iterate
#print axioms SchoenbergStarter.Control.zero_output_iff
#print axioms SchoenbergStarter.Control.zeroing_input_iff
#print axioms SchoenbergStarter.Control.zero_dynamics_eq_compression
#print axioms SchoenbergStarter.Control.diagonal_resolvent
#print axioms SchoenbergStarter.Control.normalized_transfer
#print axioms SchoenbergStarter.Control.polynomial_transfer
#print axioms SchoenbergStarter.Control.equal_residue_numerator
#print axioms SchoenbergStarter.Control.equal_residue_coalescence_iff
#print axioms SchoenbergStarter.ControlTriangle.cubic_transfer
#print axioms SchoenbergStarter.ControlTriangle.pole_radius
#print axioms SchoenbergStarter.ControlTriangle.simple_poles
#print axioms SchoenbergStarter.ControlTriangle.three_stable_poles
#print axioms SchoenbergStarter.ControlTriangle.doubled_residues
#print axioms SchoenbergStarter.ControlTriangle.doubled_transfer
#print axioms SchoenbergStarter.ControlTriangle.split_distinct
#print axioms SchoenbergStarter.ControlTriangle.split_factorization
#print axioms SchoenbergStarter.ControlTriangle.split_roots
#print axioms SchoenbergStarter.ControlTriangle.split_zero_radius
#print axioms SchoenbergStarter.ControlTriangle.split_coprime_at_roots
#print axioms SchoenbergStarter.ControlTriangle.triangle_transfer_zeros
#print axioms SchoenbergStarter.ControlTriangle.original_double_zero
#print axioms SchoenbergStarter.ControlTriangle.split_locations
#print axioms SchoenbergStarter.Isoperimetric.polygonConstant_strict
#print axioms SchoenbergStarter.Isoperimetric.polynomial_noncollinear_support_iff
#print axioms SchoenbergStarter.Isoperimetric.regular_hull_vertices
#print axioms SchoenbergStarter.Isoperimetric.support_hull_equality_iff
#print axioms SchoenbergStarter.Isoperimetric.polynomial_hull_equality_iff
#print axioms SchoenbergStarter.Isoperimetric.polynomial_isoperimetric_iff
#print axioms SchoenbergStarter.PolygonAngles.exists_angle_scale
#print axioms SchoenbergStarter.PolygonAngles.angle_scale_perimeter
#print axioms SchoenbergStarter.PolygonMetric.regularVertex_of_edge_turns
#print axioms SchoenbergStarter.PolygonMetric.regularVertex_injOn
#print axioms SchoenbergStarter.PolygonMetric.card_regular_boundary
#print axioms SchoenbergStarter.PolygonMetric.regularVertex_common_power
#print axioms SchoenbergStarter.PolygonMetric.commonPower_iff_regularBoundary
#print axioms SchoenbergStarter.PolygonMetric.metric_equality_of_regularVertex
#print axioms SchoenbergStarter.PolygonEnergy.pair_bound
#print axioms SchoenbergStarter.PolygonEnergy.equal_turn
#print axioms SchoenbergStarter.PolygonEnergy.chord_bound
#print axioms SchoenbergStarter.PolygonEnergy.closed_bound
#print axioms SchoenbergStarter.PolygonInequality.edgeList_angle
#print axioms SchoenbergStarter.PolygonInequality.edgeList_displacement
#print axioms SchoenbergStarter.PolygonInequality.edgeList_energy
#print axioms SchoenbergStarter.PolygonInequality.edgeList_area2
#print axioms SchoenbergStarter.PolygonInequality.closed_iso_bound
#print axioms SchoenbergStarter.PolygonInequality.closed_iso_tight
#print axioms SchoenbergStarter.PolygonMetric.step_primitive
#print axioms SchoenbergStarter.PolygonMetric.regularVertex_closes
#print axioms SchoenbergStarter.PolygonMetric.signedArea_translate
#print axioms SchoenbergStarter.PolygonMetric.regularPolygon_signedArea
#print axioms SchoenbergStarter.PolygonMetric.regularPolygon_perimeter
#print axioms SchoenbergStarter.PolygonMetric.regularPolygon_metric_equality
#print axioms SchoenbergStarter.PolygonMetric.skipped_neighbour_right
#print axioms SchoenbergStarter.PolygonMetric.regular_hull_order_equality
#print axioms SchoenbergStarter.PolygonMetric.regular_support_left
#print axioms SchoenbergStarter.PolygonMetric.closed_iso_equality_iff_regularVertex
#print axioms SchoenbergStarter.PolygonMetric.closed_iso_sharp_support
#print axioms SchoenbergStarter.PolygonEnergy.displacement_append
#print axioms SchoenbergStarter.PolygonEnergy.area2_append
#print axioms SchoenbergStarter.PolygonEnergy.displacement_rotate
#print axioms SchoenbergStarter.PolygonEnergy.energy_rotate
#print axioms SchoenbergStarter.PolygonEnergy.angle_rotate
#print axioms SchoenbergStarter.PolygonEnergy.area2_rotate
#print axioms SchoenbergStarter.PolygonEnergy.tightPair_at
#print axioms SchoenbergStarter.PolygonEnergy.uniform_rotation_at
#print axioms SchoenbergStarter.Audit.stable_triangle_deadbeat
#print axioms SchoenbergStarter.Audit.IsoperimetricTriangle.same_support_and_equality
#print axioms SchoenbergStarter.Audit.IsoperimetricTriangle.doubled_triangle_strict_gap
#print axioms SchoenbergStarter.Audit.radialExample_strict
#print axioms SchoenbergStarter.Audit.shifted_repeated_triangle_equality
#print axioms SchoenbergStarter.Audit.unequal_real_multiplicities_equality
#print axioms SchoenbergStarter.Audit.boundary_m2_k3
#print axioms SchoenbergStarter.Audit.boundary_crossing_three
#print axioms SchoenbergStarter.Audit.quartic_nearest_tie
#print axioms SchoenbergStarter.Audit.quartic_exact_gap
#print axioms SchoenbergStarter.Audit.quartic_radial_term
#print axioms SchoenbergStarter.Audit.quintic_data
#print axioms SchoenbergStarter.Audit.quintic_strict
