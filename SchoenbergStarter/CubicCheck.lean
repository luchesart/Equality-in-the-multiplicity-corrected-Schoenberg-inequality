import SchoenbergStarter.Correction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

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
