import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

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
