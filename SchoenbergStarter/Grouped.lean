import SchoenbergStarter.SchurAccounting

/-! The multiplicity correction for a finite Cauchy transform with positive
normalized masses. All spectral data and column groups are constructed in the proof. -/

open scoped Matrix BigOperators
open Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

/-- Multiplicity correction for positive masses of total mass one, centred at c. -/
theorem grouped_corrected_inequality {d : ℕ} (α : Fin (d+1) → ℂ)
    (t : Fin (d+1) → ℝ) (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1)
    (c : ℂ) (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) :
    correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots ≤
      (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
        (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
          (fun w => Complex.normSq (w-c))).sum) := by
  classical
  let b := normalizedSource d t
  have hb : ∑ i, star (b i) * b i = 1 := normalizedSource_normalized d t hpos
  obtain ⟨Q, hQ, hbQ, htri⟩ := schur_source_columns b α hb
  let H := Qᴴ * diagonal α * Q
  obtain ⟨h, hl⟩ := lifted_column α b Q hb hQ hbQ
  rw [← sum_residualEnergy α t hpos hs c hc Q hQ hbQ htri,
    numerator_roots_diagonal α t hpos Q hQ hbQ htri]
  apply correction_le_sum_columns α (fun j => H j j) (residualEnergy H)
  exact fun w _ => nearest_le_fiber_energy α b Q H hQ h hl w

end SchoenbergStarter
