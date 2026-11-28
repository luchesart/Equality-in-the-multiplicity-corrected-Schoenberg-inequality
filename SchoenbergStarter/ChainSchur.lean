import SchoenbergStarter.Flag

/-! # A Schur basis adapted to a prescribed length-two Jordan chain

Start with the first chain vector. Projecting the second vector onto its
orthogonal complement gives an eigenvector of the compressed operator.
These two choices put the second chain vector entirely in the columns whose
diagonal is the prescribed eigenvalue. -/

noncomputable section
open scoped InnerProductSpace
open Module

namespace SchoenbergStarter

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- The identity is also valid for the zero vector, a convenient case when projecting. -/
private theorem eigen_schur_support {n : ℕ} (A : Module.End ℂ V) (hn : finrank ℂ V = n)
    (w : ℂ) (x : V) (hAx : A x = w • x) :
    ∃ b : OrthonormalBasis (Fin n) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id ∧
      ∀ j, inner ℂ (b j) (A (b j)) ≠ w → inner ℂ (b j) x = 0 := by
  classical
  by_cases hx : x = 0
  · obtain ⟨b, hb⟩ := exists_schur_basis A hn
    exact ⟨b, hb, fun _ _ => by simp [hx]⟩
  cases n with
  | zero =>
    obtain ⟨b,hb⟩ := exists_schur_basis A hn
    exact ⟨b,hb,fun j => j.elim0⟩
  | succ n =>
    obtain ⟨v, hv, hAv, hspan⟩ := normalized_schur_eigenvector A w x hx hAx
    letI : Fact (finrank ℂ V = n + 1) := ⟨hn⟩
    have hdim : finrank ℂ (schurComplement v) = n :=
      Submodule.finrank_orthogonal_span_singleton (fun h => by simp [h] at hv)
    obtain ⟨a, ha⟩ := exists_schur_basis (schurComplementOp A v) hdim
    obtain ⟨b, hb, hzero, hsucc⟩ := prepend_schur_eigenvector A hn w v hv hAv a ha
    refine ⟨b, hb, ?_⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [hzero, hAv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    · intro _
      rw [hsucc]
      exact inner_eq_zero_symm.mp ((schurComplement v).coe_mem (a i) x hspan)

/-- The generalized eigenvector in a length-two Jordan chain has zero coordinates
outside its own diagonal group in a suitably chosen orthonormal Schur basis. -/
theorem exists_chain_schur_basis {n : ℕ} (A : Module.End ℂ V) (hn : finrank ℂ V = n)
    (w : ℂ) (x₁ x₂ : V) (hx : x₁ ≠ 0) (h₁ : A x₁ = w • x₁)
    (h₂ : A x₂ = w • x₂ + x₁) :
    ∃ b : OrthonormalBasis (Fin n) ℂ V,
      (LinearMap.toMatrix b.toBasis b.toBasis A).BlockTriangular id ∧
      ∀ j, inner ℂ (b j) (A (b j)) ≠ w → inner ℂ (b j) x₂ = 0 := by
  classical
  cases n with
  | zero =>
    obtain ⟨b,hb⟩ := exists_schur_basis A hn
    exact ⟨b,hb,fun j => j.elim0⟩
  | succ n =>
    obtain ⟨v, hv, hAv, hxv⟩ := normalized_schur_eigenvector A w x₁ hx h₁
    let U := schurComplement v
    let y := U.orthogonalProjection x₂
    have hdiff : x₂ - (y : V) ∈ ℂ ∙ v := by
      simpa only [U, schurComplement, Submodule.orthogonal_orthogonal] using
        (Submodule.sub_starProjection_mem_orthogonal (K := U) x₂)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hdiff
    have hT : schurComplementOp A v y = w • y := by
      have hd : A (x₂ - (y : V)) = w • (x₂ - (y : V)) := by
        rw [← hk, map_smul, hAv, smul_comm]
      have hc : A (y : V) = w • (y : V) + x₁ := by
        rw [map_sub, h₂, smul_sub] at hd
        calc
          A (y : V) = (w • x₂ + x₁) - (w • x₂ - w • (y : V)) := by rw [← hd]; abel
          _ = w • (y : V) + x₁ := by abel
      change U.orthogonalProjection (A (y : V)) = _
      rw [hc, map_add, map_smul, U.orthogonalProjection_mem_subspace_eq_self,
        Submodule.orthogonalProjection_orthogonal_apply_eq_zero hxv, add_zero]
    letI : Fact (finrank ℂ V = n + 1) := ⟨hn⟩
    have hdim : finrank ℂ U = n :=
      Submodule.finrank_orthogonal_span_singleton (fun h => by simp [h] at hv)
    obtain ⟨a, ha, hs⟩ := eigen_schur_support (schurComplementOp A v) hdim w y hT
    obtain ⟨b, hb, h0, hsucc⟩ := prepend_schur_eigenvector A hn w v hv hAv a ha
    refine ⟨b, hb, ?_⟩
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [h0, hAv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    · rw [hsucc]
      intro hne
      have hne' : inner ℂ (a i) (schurComplementOp A v (a i)) ≠ w := by
        change inner ℂ (a i) (U.orthogonalProjection (A (a i : V))) ≠ w
        rwa [Submodule.inner_orthogonalProjection_eq_of_mem_left]
      exact (Submodule.inner_orthogonalProjection_eq_of_mem_left (a i) x₂).symm.trans (hs i hne')

end SchoenbergStarter
