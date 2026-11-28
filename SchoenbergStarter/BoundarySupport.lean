import SchoenbergStarter.BoundaryExpansion
import Mathlib.FieldTheory.Separable

/-! Multiplicities prescribed by the boundary factor of Proposition 5.2. -/
noncomputable section
open Polynomial

namespace SchoenbergStarter.Boundary

private theorem one_sub_X_pow_order (m : ℕ) (hm : 0 < m) (z : ℂ) :
    (1 - X ^ m : ℂ[X]).rootMultiplicity z = if z ^ m = 1 then 1 else 0 := by
  classical
  let p := (X ^ m - C (1 : ℂ) : ℂ[X])
  have hp : p ≠ 0 := (monic_X_pow_sub_C (1 : ℂ) hm.ne').ne_zero
  have hneg : (1 - X ^ m : ℂ[X]) = -p := by simp [p]
  rw [hneg, ← count_roots, roots_neg, count_roots]
  by_cases hz : z ^ m = 1
  · rw [if_pos hz]
    have hsep : p.Separable := separable_X_pow_sub_C (1 : ℂ) (by exact_mod_cast hm.ne') one_ne_zero
    have hroot : p.IsRoot z := by simp [p, IsRoot, hz]
    exact Nat.le_antisymm (rootMultiplicity_le_one_of_separable hsep z)
      ((rootMultiplicity_pos hp).mpr hroot)
  · rw [if_neg hz]
    exact rootMultiplicity_eq_zero (by simpa [p, IsRoot, sub_eq_zero] using hz)

/-- The boundary factor has multiplicity (k−1) at one, multiplicity k at every
other m-th root of unity and no zeros elsewhere. -/
theorem boundaryFactor_rootMultiplicity (m k : ℕ) (hm : 2 ≤ m) (hk : 3 ≤ k) (z : ℂ) :
    (boundaryFactor m k).rootMultiplicity z =
      if z = 1 then k-1 else if z^m = 1 then k else 0 := by
  classical
  let B := boundaryFactor m k
  have hB : (1-X)*B = (1-X^m)^k := boundaryFactor_spec m k (by omega)
  change B.rootMultiplicity z = _
  have hm0 : m ≠ 0 := by omega
  have hbase : (1-X^m : ℂ[X]) ≠ 0 := by
    intro h
    have hv := congrArg (Polynomial.eval (0 : ℂ)) h
    simp [hm0] at hv
  have hprod : (1-X)*B ≠ 0 := hB ▸ pow_ne_zero _ hbase
  have h := congrArg (fun p : ℂ[X] => p.rootMultiplicity z) hB
  change ((1-X)*B).rootMultiplicity z = ((1-X^m)^k : ℂ[X]).rootMultiplicity z at h
  rw [rootMultiplicity_mul hprod, ← count_roots ((1-X^m)^k : ℂ[X]), roots_pow,
    Multiset.count_nsmul, count_roots, one_sub_X_pow_order m (by omega)] at h
  have hlin : (1-X : ℂ[X]).rootMultiplicity z = if z = 1 then 1 else 0 := by
    simpa only [pow_one] using one_sub_X_pow_order 1 Nat.zero_lt_one z
  rw [hlin] at h
  by_cases h1 : z = 1
  · subst z
    simp at h ⊢
    omega
  · by_cases hu : z^m = 1 <;> simpa [h1, hu] using h

end SchoenbergStarter.Boundary
