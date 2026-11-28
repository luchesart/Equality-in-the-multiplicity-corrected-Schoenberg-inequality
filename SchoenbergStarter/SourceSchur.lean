import SchoenbergStarter.Basis
import SchoenbergStarter.Flag

/-! An orthonormal Schur basis of a source complement in the original ambient coordinates. -/

noncomputable section

open scoped Matrix BigOperators

namespace SchoenbergStarter

/-- Apply Schur's theorem to a submodule with its induced scalar and inner product structures. -/
private theorem subspace_schur {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ E) (A : Module.End ℂ S) {d : ℕ}
    (hd : Module.finrank ℂ S = d) :
    ∃ v : OrthonormalBasis (Fin d) ℂ S,
      (LinearMap.toMatrix v.toBasis v.toBasis A).BlockTriangular id :=
  exists_schur_basis A hd

/-- Choose the source complement columns so that the diagonal compression is upper triangular. -/
theorem schur_source_columns {d : ℕ} (b α : Fin (d+1) → ℂ) (hb : ∑ i, star (b i)*b i = 1) :
    ∃ Q : Matrix (Fin (d+1)) (Fin d) ℂ, Qᴴ * Q = 1 ∧
      (∀ j, ∑ i, star (b i)*Q i j = 0) ∧ (Qᴴ * Matrix.diagonal α * Q).BlockTriangular id := by
  obtain ⟨v, hv⟩ := subspace_schur (E := EuclideanSpace ℂ (Fin (d+1))) (sourcePerp b)
      (compressionOp b α) (sourcePerp_finrank b hb)
  refine ⟨basisColumns v, basisColumns_gram v, basisColumns_orthogonal v, ?_⟩
  rwa [← compressionOp_toMatrix v α]

end SchoenbergStarter
