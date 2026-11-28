import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Tactic

/-! # A Schur basis for the finite complex compression

Peel off one unit eigenvector, compress to its orthogonal complement, and
repeat. The diagonal of the resulting upper triangular matrix enumerates all
characteristic roots with their algebraic multiplicities. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate BigOperators
open Module Polynomial

namespace SchoenbergStarter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem schur_entry {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ V)
    (A : Module.End ℂ V) (i j : Fin n) :
    LinearMap.toMatrix b.toBasis b.toBasis A i j = inner ℂ (b i) (A (b j)) := by
  rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  rfl

/-- Orthogonal complement of the first vector in a Schur basis. -/
abbrev schurComplement (v : V) := (ℂ ∙ v)ᗮ

/-- Compression of the linear map after removing one basis vector. -/
abbrev schurComplementOp (A : Module.End ℂ V) (v : V) : Module.End ℂ (schurComplement v) :=
  (schurComplement v).orthogonalProjection.toLinearMap ∘ₗ A ∘ₗ (schurComplement v).subtype

/-- Prepending a chosen unit eigenvector to a Schur basis of the compression
produces a Schur basis of the full operator. -/
theorem prepend_schur_eigenvector {n : ℕ} (A : Module.End ℂ V) (hn : finrank ℂ V = n + 1)
    (w : ℂ) (v : V) (hv : ‖v‖ = 1) (hAv : A v = w • v)
    (a : OrthonormalBasis (Fin n) ℂ (schurComplement v))
    (ha : (LinearMap.toMatrix a.toBasis a.toBasis (schurComplementOp A v)).BlockTriangular id) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id ∧
      b 0 = v ∧ ∀ i, b i.succ = (a i : V) := by
  classical
  let f := Matrix.vecCons v (fun i : Fin n => (a i : V))
  have hf : Orthonormal ℂ f := by
    apply orthonormal_vecCons_iff.mpr
    exact ⟨hv, fun i => Submodule.mem_orthogonal_singleton_iff_inner_right.mp (a i).property,
      a.orthonormal⟩
  have hspan := hf.linearIndependent.span_eq_top_of_card_eq_finrank' (by simpa using hn.symm)
  let b := OrthonormalBasis.mk hf hspan.ge
  have hb : ⇑b = f := OrthonormalBasis.coe_mk _ _
  refine ⟨b, ?_, by rw [hb]; rfl, fun i => by rw [hb]; rfl⟩
  intro i j hij
  rw [schur_entry, hb]
  change j < i at hij
  induction i using Fin.cases with
  | zero => exact (Fin.not_lt_zero _ hij).elim
  | succ i =>
    induction j using Fin.cases with
    | zero =>
      change inner ℂ (a i : V) (A v) = 0
      rw [hAv, inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (a i).property,
        mul_zero]
    | succ j =>
      have hh := ha (Fin.succ_lt_succ_iff.mp hij)
      rw [schur_entry] at hh
      exact (Submodule.inner_orthogonalProjection_eq_of_mem_left (a i) (A (a j : V))).symm.trans hh

omit [FiniteDimensional ℂ V] in
/-- Normalize a given eigenvector while retaining its line. -/
theorem normalized_schur_eigenvector (A : Module.End ℂ V) (w : ℂ) (x : V) (hx : x ≠ 0)
    (hAx : A x = w • x) :
    ∃ v : V, ‖v‖ = 1 ∧ A v = w • v ∧ x ∈ ℂ ∙ v := by
  let k : ℂ := (‖x‖⁻¹ : ℂ)
  have hk : k ≠ 0 := by simp [k, hx]
  refine ⟨k • x, norm_smul_inv_norm hx, ?_, ?_⟩
  · rw [map_smul, hAx, smul_comm]
  · rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hk) x]
    exact Submodule.mem_span_singleton_self x

/-- Any finite-dimensional complex endomorphism has an orthonormal upper triangular basis. -/
theorem exists_schur_basis {n : ℕ} (A : Module.End ℂ V) (hn : finrank ℂ V = n) :
    ∃ b : OrthonormalBasis (Fin n) ℂ V, (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id := by
  classical
  induction n generalizing V with
  | zero =>
    exact ⟨(stdOrthonormalBasis ℂ V).reindex (finCongr hn), fun i => i.elim0⟩
  | succ n ih =>
    letI : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨z, hz⟩ := A.exists_eigenvalue
    obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
    obtain ⟨v, hv, hAv, _⟩ := normalized_schur_eigenvector A z x hx.2 hx.apply_eq_smul
    letI : Fact (finrank ℂ V = n + 1) := ⟨hn⟩
    have hU : finrank ℂ (schurComplement v) = n :=
      Submodule.finrank_orthogonal_span_singleton (fun h => by simp [h] at hv)
    obtain ⟨a, ha⟩ := ih (schurComplementOp A v) hU
    obtain ⟨b, hb, _, _⟩ := prepend_schur_eigenvector A hn z v hv hAv a ha
    exact ⟨b, hb⟩

/-- The diagonal of an upper triangular matrix enumerates its characteristic
roots, including all algebraic multiplicities. -/
theorem triangular_roots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M.BlockTriangular id) :
    M.charpoly.roots = Finset.univ.val.map (fun j => M j j) := by
  rw [Matrix.charpoly_of_upperTriangular _ hM]
  unfold Finset.prod
  simpa only [Multiset.map_map, Function.comp_def] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map (fun j => M j j))

end SchoenbergStarter
