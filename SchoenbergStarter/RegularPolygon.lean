import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Fintype.EquivFin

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
