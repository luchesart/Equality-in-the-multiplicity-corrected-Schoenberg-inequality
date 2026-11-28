import SchoenbergStarter.SourceSchur
import SchoenbergStarter.Frobenius
import SchoenbergStarter.CoordinateEnergy
import SchoenbergStarter.Correction

/-! Exact energy accounting shared by the distance bound and its radial refinement. -/
open scoped BigOperators Matrix
open Matrix PolynomialGeometry PolynomialGeometry.CompressionDet
namespace SchoenbergStarter

noncomputable def residualEnergy {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (j : Fin d) : ℝ :=
  ∑ k, Complex.normSq ((H - diagonal (fun l => H l l)) k j)

theorem numerator_roots_diagonal {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (normalizedSource d t i) * Q i j = 0)
    (htri : (Qᴴ * diagonal α * Q).BlockTriangular id) :
    (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      Finset.univ.val.map (fun j => (Qᴴ * diagonal α * Q) j j) := by
  rw [← positive_weight_compression_charpoly d α t Q hpos hQ hbQ]
  exact triangular_roots _ htri

theorem sum_residualEnergy {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (hbQ : ∀ j, ∑ i, star (normalizedSource d t i) * Q i j = 0)
    (htri : (Qᴴ * diagonal α * Q).BlockTriangular id) :
    (∑ j, residualEnergy (Qᴴ * diagonal α * Q) j) =
      (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
        (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
          (fun w => Complex.normSq (w-c))).sum) := by
  have h := compression_frobenius d (fun i => α i-c) (normalizedSource d t) t Q
    (normalizedSource_normalized d t hpos) hQ hbQ
    (fun i => by simpa [hs] using normalizedSource_weight d t hpos i) hc
  rw [compression_sub_center _ c Q hQ, centered_energy_parts] at h
  rw [numerator_roots_diagonal α t hpos Q hQ hbQ htri, sum_map_columns]
  exact eq_sub_iff_add_eq.mpr h

theorem fiber_ambient_eq {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (h : Fin d → ℂ)
    (hl : ∀ i j, α i * Q i j = b i * h j + (Q * H) i j) (w : ℂ) :
    let s := Finset.univ.filter (fun j => H j j = w)
    (∑ j ∈ s, ∑ i, Complex.normSq ((α i - w) * Q i j - b i * h j)) =
       ∑ j ∈ s, residualEnergy H j := by
  intro s
  apply Finset.sum_congr rfl
  intro j hj
  have hjw : H j j = w := (Finset.mem_filter.mp hj).2
  rw [← hjw]
  exact residual_column_energy α b Q H hQ h hl j

theorem nearest_le_fiber_energy {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (h : Fin d → ℂ)
    (hl : ∀ i j, α i * Q i j = b i * h j + (Q * H) i j) (w : ℂ) :
    let s := Finset.univ.filter (fun j => H j j = w)
    Schoenberg.nearestSum (s.card - 1) (fun i => Complex.normSq (α i-w)) ≤
      ∑ j ∈ s, residualEnergy H j := by
  intro s
  exact (block_column_nearest Q hQ s (fun i => α i - w) b h).trans_eq
    (fiber_ambient_eq α b Q H hQ h hl w)

end SchoenbergStarter
