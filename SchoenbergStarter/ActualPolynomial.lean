import PolynomialGeometry.Source
import Mathlib.Analysis.Complex.Polynomial.Basic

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
