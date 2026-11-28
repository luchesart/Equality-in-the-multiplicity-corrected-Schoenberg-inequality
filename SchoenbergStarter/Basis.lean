import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Coordinate realization of the compression of a diagonal map to one orthogonal complement. -/

open scoped BigOperators Matrix InnerProductSpace

noncomputable section

namespace SchoenbergStarter

variable {d : ℕ}

abbrev sourcePerp (b : Fin (d+1) → ℂ) : Submodule ℂ (EuclideanSpace ℂ (Fin (d+1))) :=
  (ℂ ∙ (WithLp.toLp 2 b : EuclideanSpace ℂ (Fin (d+1))))ᗮ

theorem sourcePerp_finrank (b : Fin (d+1) → ℂ) (hb : ∑ i, star (b i) * b i = 1) :
    Module.finrank ℂ (sourcePerp b) = d := by
  have hv : (WithLp.toLp 2 b : EuclideanSpace ℂ (Fin (d+1))) ≠ 0 := by
    intro h
    have h0 : ∀ i, b i = 0 := fun i => congrArg (fun x : EuclideanSpace ℂ (Fin (d+1)) => x i) h
    simp [h0] at hb
  letI : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin (d+1))) = d+1) := ⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton hv

/-- Compress the diagonal operator by orthogonally projecting its output to the source complement. -/
noncomputable def compressionOp (b z : Fin (d+1) → ℂ) : Module.End ℂ (sourcePerp b) :=
  (sourcePerp b).orthogonalProjection.toLinearMap.comp <|
    (Matrix.toEuclideanLin (Matrix.diagonal z)).comp (sourcePerp b).subtype

/-- The columns are the original ambient coordinates of the chosen orthonormal basis. -/
def basisColumns {b : Fin (d+1) → ℂ} (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b)) :
    Matrix (Fin (d+1)) (Fin d) ℂ :=
  fun i j => ((v j : sourcePerp b) : EuclideanSpace ℂ (Fin (d+1))) i

theorem basisColumns_gram {b : Fin (d+1) → ℂ} (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b)) :
    (basisColumns v)ᴴ * basisColumns v = 1 := by
  classical
  ext i j
  have h := v.inner_eq_ite i j
  change inner ℂ ((v i).val) ((v j).val) = _ at h
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, basisColumns, mul_comm] using h

theorem basisColumns_orthogonal {b : Fin (d+1) → ℂ} (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b))
    (j : Fin d) : ∑ i, star (b i) * basisColumns v i j = 0 := by
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (v j).property
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, basisColumns,
    mul_comm] using h

theorem compressionOp_toMatrix {b : Fin (d+1) → ℂ} (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b))
    (z : Fin (d+1) → ℂ) :
    LinearMap.toMatrix v.toBasis v.toBasis (compressionOp b z) =
      (basisColumns v)ᴴ * Matrix.diagonal z * basisColumns v := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply, v.coe_toBasis_repr_apply, v.repr_apply_apply]
  change inner ℂ (v i) ((sourcePerp b).orthogonalProjection
      (Matrix.toEuclideanLin (Matrix.diagonal z) (v j).val)) = _
  rw [Submodule.inner_orthogonalProjection_eq_of_mem_left, EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, basisColumns, Matrix.diagonal,
    Matrix.conjTranspose_apply, mul_comm, mul_left_comm, mul_assoc]

end SchoenbergStarter
