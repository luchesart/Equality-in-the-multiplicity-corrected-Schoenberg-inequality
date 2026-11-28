import SchoenbergStarter.Column

open Matrix PolynomialGeometry.CompressionDet
open scoped BigOperators Matrix

namespace SchoenbergStarter

/-- Ambient coordinates of a compressed residual.  The removed component is a
multiple of the same source vector in every column. -/
theorem lifted_column {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) :
    ∃ h : Fin d → ℂ, ∀ i j,
      α i * Q i j = b i * h j + (Q * (Qᴴ * diagonal α * Q)) i j := by
  let U := sourceCoordinates d b Q
  let A := diagonal α * Q
  have hU : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp (sourceCoordinates_unitary d b Q hb hQ hbQ)
  have hfactor : A = U * (Uᴴ * A) := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  refine ⟨fun j => (Uᴴ * A) 0 j, ?_⟩
  intro i j
  have hij := congrArg (fun T : Matrix (Fin (d+1)) (Fin d) ℂ => T i j) hfactor
  change A i j = ∑ k, U i k * (Uᴴ * A) k j at hij
  rw [Fin.sum_univ_succ] at hij
  rw [show α i * Q i j = A i j from (Matrix.diagonal_mul α Q i j).symm, Matrix.mul_assoc]
  simpa only [A, Matrix.diagonal_mul, U, sourceCoordinates_zero, sourceCoordinates_succ,
    Matrix.mul_apply, Matrix.conjTranspose_apply] using hij

/-- The energy left in column j after removing its diagonal term, expressed
in ambient coordinates.  No ordering of columns with the same diagonal is needed. -/
theorem residual_column_energy {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (h : Fin d → ℂ)
    (hl : ∀ i j, α i * Q i j = b i * h j + (Q * H) i j) (j : Fin d) :
    ∑ i, Complex.normSq ((α i - H j j) * Q i j - b i * h j) =
      ∑ k, Complex.normSq ((H - diagonal (fun l => H l l)) k j) := by
  let R := H - diagonal (fun l => H l l)
  have hv (i) : (α i - H j j) * Q i j - b i * h j = (Q * R) i j := by
    simp only [R, Matrix.mul_sub, Matrix.sub_apply, Matrix.mul_diagonal]
    rw [sub_mul, hl]
    ring
  simp_rw [hv]
  exact column_isometry_normSq Q hQ (fun k => R k j)

/-- Per-column separation of the diagonal of a centred compression. -/
theorem centered_energy_parts {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) :
    (∑ j, ∑ k, Complex.normSq ((H - diagonal (fun _ => c) : Matrix (Fin d) (Fin d) ℂ) k j)) =
    (∑ j, ∑ k, Complex.normSq ((H - diagonal (fun l => H l l)) k j)) +
      ∑ j, Complex.normSq (H j j - c) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun k => Complex.normSq ((H - diagonal (fun l => H l l)) k j)) (Finset.mem_univ j)]
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, sub_self, map_zero, add_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [Matrix.diagonal_apply_ne _ (Finset.ne_of_mem_erase hi)]

end SchoenbergStarter
