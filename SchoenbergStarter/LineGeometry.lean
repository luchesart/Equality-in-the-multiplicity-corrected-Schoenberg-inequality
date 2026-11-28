import SchoenbergStarter.Geometry
import Mathlib.Analysis.Complex.Norm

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
