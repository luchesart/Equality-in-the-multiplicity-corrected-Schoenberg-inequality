import SchoenbergStarter.Grouped
import SchoenbergStarter.Geometry

/-! In Schur coordinates a diagonal operator with sources on a real affine
line compresses to a scalar plus a multiple of a Hermitian matrix.  Once
triangular, it is therefore diagonal and has zero Frobenius deficit. -/

noncomputable section
open scoped BigOperators Matrix
open Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

/-- The nearest-distance correction is a sum of nonnegative terms. -/
theorem correction_nonneg {I : Type*} [Fintype I] (α : I → ℂ) (r : Multiset ℂ) :
    0 ≤ correction α r := by
  classical
  apply Finset.sum_nonneg
  intro w _
  dsimp only [Schoenberg.nearestSum]
  split
  · apply Finset.le_inf'
    exact fun s _ => Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  · exact Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)

/-- For line-supported sources an upper triangular compression is already
diagonal in the same orthonormal coordinates. -/
theorem sourceLine_schur_diagonal {d : ℕ} (α : Fin (d+1) → ℂ) (hline : SourceLine α)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (hQ : Qᴴ * Q = 1)
    (htri : (Qᴴ * diagonal α * Q).BlockTriangular id) :
    Qᴴ * diagonal α * Q = diagonal (fun j => (Qᴴ * diagonal α * Q) j j) := by
  classical
  obtain ⟨a,u,hu,hr⟩ := hline
  choose r hr using hr
  let R := Qᴴ * diagonal (fun i => (r i : ℂ)) * Q
  have hHerm : Rᴴ = R := by
    have hD : (diagonal (fun i => (r i : ℂ)))ᴴ = diagonal (fun i => (r i : ℂ)) := by
      rw [Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      exact Complex.conj_ofReal _
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD,
      Matrix.mul_assoc]
  have hdecomp : diagonal α =
      a • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) + u • diagonal (fun i => (r i : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [hr, mul_comm]
    · simp [hij]
  have hH : Qᴴ * diagonal α * Q = a • (1 : Matrix (Fin d) (Fin d) ℂ) + u • R := by
    rw [hdecomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hQ, Matrix.mul_smul, Matrix.smul_mul]
  have hentry (i j : Fin d) (hij : i ≠ j) :
      (Qᴴ * diagonal α * Q) i j = u * R i j := by
    rw [hH]
    simp [hij]
  have hlower (i j : Fin d) (hij : j < i) : R i j = 0 := by
    exact (mul_eq_zero.mp ((hentry i j (ne_of_gt hij)).symm.trans (htri hij))).resolve_left hu
  ext i j
  by_cases hij : i = j
  · subst j
    exact (Matrix.diagonal_apply_eq _ _).symm
  · rw [Matrix.diagonal_apply_ne _ hij, hentry i j hij]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M i j) hHerm
      change star (R j i) = R i j at hh
      rw [← hh, hlower j i hlt, star_zero, mul_zero]
    · rw [hlower i j hgt, mul_zero]

/-- Both the classical deficit and the correction vanish on a real affine
line.  No simplicity or multiplicity assertion about critical roots is
assumed. -/
theorem sourceLine_grouped_zero {d : ℕ} (α : Fin (d+1) → ℂ)
    (t : Fin (d+1) → ℝ) (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1)
    (c : ℂ) (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) (hline : SourceLine α) :
    let roots := (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots
    (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
      (roots.map (fun w => Complex.normSq (w-c))).sum = 0 ∧ correction α roots = 0 := by
  classical
  intro roots
  let b := normalizedSource d t
  have hb : ∑ i, star (b i) * b i = 1 := normalizedSource_normalized d t hpos
  obtain ⟨Q, hQ, hbQ, htri⟩ := schur_source_columns b α hb
  have hdiag := sourceLine_schur_diagonal α hline Q hQ htri
  have hzero : (Qᴴ * diagonal α * Q) - diagonal (fun j => (Qᴴ * diagonal α * Q) j j) = 0 :=
    sub_eq_zero.mpr hdiag
  have hD := (sum_residualEnergy α t hpos hs c hc Q hQ hbQ htri).symm
  simp only [residualEnergy, hzero, Matrix.zero_apply, map_zero, Finset.sum_const_zero] at hD
  refine ⟨hD, le_antisymm ?_ (correction_nonneg α roots)⟩
  exact (grouped_corrected_inequality α t hpos hs c hc).trans_eq hD

end SchoenbergStarter
