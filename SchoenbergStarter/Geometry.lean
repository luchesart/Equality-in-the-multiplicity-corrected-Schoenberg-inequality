import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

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
