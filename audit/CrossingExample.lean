import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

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
