import SchoenbergStarter.SchurAccounting
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # A prescribed last Schur entry

A root of the characteristic polynomial makes the range of A − wI proper.
Its orthogonal complement supplies a left eigenvector. Appending its unit
normalization to a Schur basis of the complementary compression puts w last.
No ordering or simplicity assumption is needed to construct this basis. -/

noncomputable section
open scoped BigOperators InnerProductSpace Matrix
open Module Matrix Polynomial PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

private theorem exists_unit_left_eigenvector (A : Module.End ℂ V) (w : ℂ)
    (hw : A.charpoly.IsRoot w) :
    ∃ v : V, ‖v‖ = 1 ∧ ∀ x, inner ℂ v (A x) = w * inner ℂ v x := by
  let T := A - w • LinearMap.id
  have hker : LinearMap.ker T ≠ ⊥ := by
    have h := (A.hasEigenvalue_iff_isRoot_charpoly w).mpr hw
    simpa only [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def] using h
  have hr : (LinearMap.range T)ᗮ ≠ ⊥ :=
    fun h => hker (LinearMap.ker_eq_bot_iff_range_eq_top.mpr (Submodule.orthogonal_eq_bot_iff.mp h))
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
  let v : V := (‖u‖⁻¹ : ℂ) • u
  have hm : v ∈ (LinearMap.range T)ᗮ := (LinearMap.range T)ᗮ.smul_mem _ hu
  refine ⟨v, norm_smul_inv_norm hu0, ?_⟩
  intro x
  have h : inner ℂ v (T x) = 0 :=
    inner_eq_zero_symm.mp (hm (T x) ⟨x,rfl⟩)
  simpa only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sub_right, inner_smul_right, sub_eq_zero] using h

private theorem append_left_eigenvector {n : ℕ} (A : Module.End ℂ V)
    (hn : finrank ℂ V = n+1) (w : ℂ) (v : V) (hv : ‖v‖ = 1)
    (hleft : ∀ x, inner ℂ v (A x) = w * inner ℂ v x) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id ∧ b (Fin.last n) = v := by
  classical
  let U := schurComplement v
  letI : Fact (finrank ℂ V = n+1) := ⟨hn⟩
  have hdim : finrank ℂ U = n :=
    Submodule.finrank_orthogonal_span_singleton (fun h => by simp [h] at hv)
  obtain ⟨a,ha⟩ := exists_schur_basis (schurComplementOp A v) hdim
  let f : Fin (n+1) → V := Fin.snoc (fun i : Fin n => (a i : V)) v
  have hf : Orthonormal ℂ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp [f, hv, inner_self_eq_norm_sq_to_K]
    · rename_i j
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j).symm, if_false]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (a j).property
    · rename_i i
      simp only [f, Fin.snoc_last, Fin.snoc_castSucc, Fin.castSucc_ne_last, if_false]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (a i).property
    · rename_i i j
      simpa only [f, Fin.snoc_castSucc, Fin.castSucc_inj] using a.inner_eq_ite i j
  let b := OrthonormalBasis.mk hf
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using hn.symm)).ge
  have hb : ⇑b = f := OrthonormalBasis.coe_mk _ _
  refine ⟨b, ?_, by rw [hb]; exact Fin.snoc_last ..⟩
  intro i j hij
  change j < i at hij
  rw [schur_entry, hb]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact (lt_irrefl _ hij).elim
  · rename_i j
    simp only [f, Fin.snoc_last, Fin.snoc_castSucc, hleft,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (a j).property, mul_zero]
  · exact (not_lt_of_ge (Fin.le_last _) hij).elim
  · rename_i i j
    have hh := ha (show j < i from hij)
    rw [schur_entry] at hh
    simpa only [Fin.snoc_castSucc, f, schurComplementOp, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
      Submodule.inner_orthogonalProjection_eq_of_mem_left] using hh

private theorem last_schur_row {d : ℕ} (A : Module.End ℂ V) (hd : finrank ℂ V = d)
    (w : ℂ) (heig : A.charpoly.IsRoot w) :
    ∃ (a : OrthonormalBasis (Fin d) ℂ V) (j : Fin d),
      (LinearMap.toMatrix a.toBasis a.toBasis A).BlockTriangular id ∧
      LinearMap.toMatrix a.toBasis a.toBasis A j j = w ∧
      ∀ k, k ≠ j → LinearMap.toMatrix a.toBasis a.toBasis A j k = 0 := by
  obtain ⟨v,hv,hleft⟩ := exists_unit_left_eigenvector A w heig
  cases d with
  | zero =>
    have hv0 : v ≠ 0 := fun h => by simp [h] at hv
    exact ((Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v,hv0⟩).ne' hd).elim
  | succ n =>
    obtain ⟨a,ha,hlast⟩ := append_left_eigenvector A hd w v hv hleft
    refine ⟨a, Fin.last n, ha, ?_, ?_⟩
    · rw [schur_entry, hlast, hleft, inner_self_eq_norm_sq_to_K, hv]
      simp
    · intro k hk
      rw [schur_entry, hlast, hleft, ← hlast, a.orthonormal.inner_eq_zero hk.symm, mul_zero]

/-- Specialize the finite-dimensional statement to a subspace, where its inner product
and scalar structures are the induced structures. -/
private theorem last_schur_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ E) {d : ℕ} (A : Module.End ℂ S)
    (hd : finrank ℂ S = d) (w : ℂ) (heig : A.charpoly.IsRoot w) :
    ∃ (a : OrthonormalBasis (Fin d) ℂ S) (j : Fin d),
      (LinearMap.toMatrix a.toBasis a.toBasis A).BlockTriangular id ∧
      LinearMap.toMatrix a.toBasis a.toBasis A j j = w ∧
      ∀ k, k ≠ j → LinearMap.toMatrix a.toBasis a.toBasis A j k = 0 :=
  last_schur_row A hd w heig

/-- For any root w of the grouped numerator, choose an upper triangular
compression with w on its last row and every other entry of that row zero. -/
theorem schur_simple_source_columns {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (w : ℂ)
    (hw : w ∈ (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots) :
    ∃ Q : Matrix (Fin (d+1)) (Fin d) ℂ, ∃ j : Fin d,
      Qᴴ * Q = 1 ∧ (∀ k, ∑ i, star (normalizedSource d t i) * Q i k = 0) ∧
      (Qᴴ * diagonal α * Q).BlockTriangular id ∧ (Qᴴ * diagonal α * Q) j j = w ∧
      ∀ k, k ≠ j → (Qᴴ * diagonal α * Q) j k = 0 := by
  classical
  let b := normalizedSource d t
  let A := compressionOp b α
  have hd := sourcePerp_finrank b (normalizedSource_normalized d t hpos)
  let a₀ := (stdOrthonormalBasis ℂ (sourcePerp b)).reindex (finCongr hd)
  have hchar : A.charpoly = Source.numerator Finset.univ α (fun i => (t i : ℂ)) := by
    rw [← A.charpoly_toMatrix a₀.toBasis, compressionOp_toMatrix]
    exact positive_weight_compression_charpoly d α t (basisColumns a₀) hpos
      (basisColumns_gram a₀) (basisColumns_orthogonal a₀)
  have heig : A.charpoly.IsRoot w := hchar.symm ▸ isRoot_of_mem_roots hw
  obtain ⟨a,j,ha,hwdiag,hrow⟩ := last_schur_subspace (E := EuclideanSpace ℂ (Fin (d+1)))
    (sourcePerp b) A hd w heig
  refine ⟨basisColumns a, j, basisColumns_gram a, basisColumns_orthogonal a, ?_, ?_, ?_⟩
  · rwa [← compressionOp_toMatrix]
  · rwa [← compressionOp_toMatrix]
  · rwa [← compressionOp_toMatrix]

end SchoenbergStarter
