import SchoenbergStarter.RadialColumn
import SchoenbergStarter.RadialCoordinates
import SchoenbergStarter.RadialNearest

/-! The quantitative contribution of the Schur columns supporting the second chain vector. -/
noncomputable section
open scoped BigOperators Matrix
open Matrix Complex

namespace SchoenbergStarter

/-- Once the second reciprocal vector belongs to a given group of columns, the
group pays the nearest-distance correction plus the explicit radial factor. -/
theorem radial_fiber_bound {d : ℕ} (α b : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (w : ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (s : Finset (Fin d)) (y : Fin d → ℂ)
    (hc : 2 ≤ s.card) (ht : ∀ i, 0 < t i) (hsum : ∑ i, t i = 1)
    (hb : ∑ i, star (b i) * b i = 1) (hw : ∀ i, normSq (b i) = t i)
    (hQ : Qᴴ * Q = 1) (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (hsep : ∀ i, w ≠ α i) (hsupp : ∀ j, j ∉ s → y j = 0)
    (hker : ∑ i, star (b i) * (α i * (Q *ᵥ y) i) = 0)
    (hx : ∀ i, normSq ((Q *ᵥ y) i) = t i / (normSq (α i - w))^2) :
    Schoenberg.nearestSum (s.card - 1) (fun i => normSq (α i - w)) +
      radialFactor t (fun i => normSq (α i - w)) ≤
      ∑ j ∈ s, ∑ i, normSq ((α i - w) * Q i j - b i * sourceRow α b Q j) := by
  classical
  let dist := fun i => normSq (α i - w)
  have hd (i) : 0 < dist i := normSq_pos.mpr (sub_ne_zero.mpr (hsep i).symm)
  have hpos : 0 < ∑ i, normSq ((Q *ᵥ y) i) :=
    Finset.sum_pos (fun i _ => by
      rw [hx]; exact div_pos (ht i) (sq_pos_of_pos (hd i))) Finset.univ_nonempty
  obtain ⟨v,hv,hker',hcoord⟩ := restricted_radial_witness α b _ Q hQ s y hsupp rfl hker hpos
  have hc' : 2 ≤ Fintype.card s := by simpa using hc
  obtain ⟨q,hq,hm,he⟩ := block_column_witness_weights (restrictColumns Q s)
    (restrictColumns_gram Q hQ s) (fun i => α i - w) b (fun j => sourceRow α b Q j.val)
    v hc' (restrictColumns_row_capacity b Q hb hQ hbQ s) hv hker'
  have hmass : ∑ i, q i = ((s.card - 1 : ℕ) : ℝ) := by
    rw [hm, Fintype.card_coe, Nat.cast_sub (by omega : 1 ≤ s.card)]
    simp
  have hlo (i) : (t i / (dist i)^2) / (∑ j, t j / (dist j)^2) ≤ q i := by
    have hh := (hq i).1
    rw [hcoord i] at hh
    simpa only [hx, dist] using hh
  have hhi (i) : q i ≤ 1 - t i := by simpa only [hw] using (hq i).2
  have hbound := (nearestSum_add_radialFactor_le (s.card - 1) t dist q ht hsum hd
    hmass hlo hhi).trans he
  rw [Finset.sum_comm] at hbound
  rw [← Finset.sum_coe_sort s (fun j => ∑ i, normSq ((α i - w) * Q i j - b i * sourceRow α b Q j))]
  exact hbound

end SchoenbergStarter
