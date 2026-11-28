import SchoenbergStarter.Nearest
import Mathlib.Data.Complex.Basic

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
