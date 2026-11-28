import SchoenbergStarter.GroupedNecessity
import SchoenbergStarter.CollinearConverse
import SchoenbergStarter.RegularGroupedConverse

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
