import SchoenbergStarter.RadialPolynomial
import SchoenbergStarter.MultiplePolygon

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
