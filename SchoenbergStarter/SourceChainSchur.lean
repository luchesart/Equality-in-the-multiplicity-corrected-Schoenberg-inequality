import SchoenbergStarter.RadialChain
import SchoenbergStarter.ChainSchur

/-! Transport the distinguished second chain vector into Schur coordinates. -/

open scoped Matrix BigOperators InnerProductSpace
open Matrix Polynomial PolynomialGeometry PolynomialGeometry.CompressionDet
noncomputable section
namespace SchoenbergStarter
variable {d : ℕ}

/-- The coefficients of a vector in the source complement reproduce its original ambient
coordinates by matrix multiplication, even if the chosen basis does not preserve the axes. -/
theorem basisColumns_mul_repr {b : Fin (d+1) → ℂ}
    (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b)) (x : sourcePerp b) (i : Fin (d+1)) :
    (basisColumns v *ᵥ (fun j => v.repr x j)) i = x.val i := by
  let L : sourcePerp b →ₗ[ℂ] ℂ :=
    (PiLp.projₗ 2 (𝕜 := ℂ) (β := fun _ : Fin (d+1) => ℂ) i).comp (sourcePerp b).subtype
  calc
    _ = ∑ j, v.repr x j * L (v j) :=
      Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    _ = L x := by
      have h := congrArg (fun y : sourcePerp b => L y) (v.sum_repr x)
      simpa only [map_sum, map_smul, smul_eq_mul] using h

private theorem x₂_norm_at {b α : Fin (d+1) → ℂ} {t : Fin (d+1) → ℝ}
    (hw : ∀ i, star (b i)*b i = (t i : ℂ)) (w : ℂ) (i : Fin (d+1)) :
    Complex.normSq (b i / (α i-w)^2) = t i / (Complex.normSq (α i-w))^2 := by
  have h : Complex.normSq (b i) = t i := by
    apply Complex.ofReal_injective
    simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def] using hw i
  rw [map_div₀, map_pow, h]

private theorem radial_source_columns_from_basis
    (α b : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ) (w : ℂ)
    (v : OrthonormalBasis (Fin d) ℂ (sourcePerp b)) (x : sourcePerp b)
    (htri : (LinearMap.toMatrix v.toBasis v.toBasis (compressionOp b α)).BlockTriangular id)
    (hoff : ∀ j, inner ℂ (v j) (compressionOp b α (v j)) ≠ w → inner ℂ (v j) x = 0)
    (hcoords : ∀ i, x.val i = b i / (α i-w)^2)
    (hweight : ∀ i, star (b i)*b i = (t i : ℂ))
    (hmom : ∑ i, star (b i)*(α i*x.val i) = 0) :
    ∃ (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (u : Fin d → ℂ),
      Qᴴ*Q = 1 ∧ (∀ j, ∑ i, star (b i)*Q i j = 0) ∧
      (Qᴴ*diagonal α*Q).BlockTriangular id ∧
      (∀ j, (Qᴴ*diagonal α*Q) j j ≠ w → u j = 0) ∧
      (∀ i, (Q *ᵥ u) i = b i / (α i-w)^2) ∧
      (∑ i, star (b i)*(α i*(Q *ᵥ u) i)) = 0 ∧
      (∀ i, Complex.normSq ((Q *ᵥ u) i) = t i / (Complex.normSq (α i-w))^2) := by
  refine ⟨basisColumns v,fun j => v.repr x j,basisColumns_gram v,basisColumns_orthogonal v,
    ?_,?_,?_,?_,?_⟩
  · rwa [← compressionOp_toMatrix v α]
  · intro j hj
    change v.repr x j = 0
    rw [v.repr_apply_apply]
    apply hoff j
    rw [← compressionOp_toMatrix v α, LinearMap.toMatrix_apply, v.coe_toBasis_repr_apply, v.repr_apply_apply] at hj
    exact hj
  · intro i
    exact (basisColumns_mul_repr v x i).trans (hcoords i)
  · simpa only [basisColumns_mul_repr] using hmom
  · intro i
    rw [basisColumns_mul_repr,hcoords]
    exact x₂_norm_at hweight w i

/-- Specialize the adapted Schur theorem to an operator on a subspace with induced geometry. -/
private theorem subspace_chain_schur {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (S : Submodule ℂ E) (A : Module.End ℂ S) {d : ℕ}
    (hd : Module.finrank ℂ S = d) (w : ℂ) (x₁ x₂ : S) (hx : x₁ ≠ 0)
    (h₁ : A x₁ = w • x₁) (h₂ : A x₂ = w • x₂ + x₁) :
    ∃ v : OrthonormalBasis (Fin d) ℂ S,
      (LinearMap.toMatrix v.toBasis v.toBasis A).BlockTriangular id ∧
      ∀ j, inner ℂ (v j) (A (v j)) ≠ w → inner ℂ (v j) x₂ = 0 :=
  exists_chain_schur_basis A hd w x₁ x₂ hx h₁ h₂

/-- A repeated numerator root selects a Schur representation whose matching diagonal
columns contain the explicit second chain vector, with its exact radial mass at every source. -/
theorem radial_source_columns (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (w : ℂ)
    (hsep : ∀ i, w ≠ α i)
    (hroot : (X - C w)^2 ∣ Source.numerator Finset.univ α (fun i => (t i : ℂ))) :
    let b := normalizedSource d t
    ∃ (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (u : Fin d → ℂ),
      Qᴴ*Q = 1 ∧ (∀ j, ∑ i, star (b i)*Q i j = 0) ∧
      (Qᴴ*diagonal α*Q).BlockTriangular id ∧
      (∀ j, (Qᴴ*diagonal α*Q) j j ≠ w → u j = 0) ∧
      (∀ i, (Q *ᵥ u) i = b i / (α i-w)^2) ∧
      (∑ i, star (b i)*(α i*(Q *ᵥ u) i)) = 0 ∧
      (∀ i, Complex.normSq ((Q *ᵥ u) i) = t i / (Complex.normSq (α i-w))^2) := by
  let b := normalizedSource d t
  obtain ⟨x₁,x₂,hx,h₁,h₂,_,hcoords,hm⟩ := source_double_chain α t hpos hs w hsep hroot
  have hb := normalizedSource_normalized d t hpos
  obtain ⟨v,htri,hoff⟩ := subspace_chain_schur (E := EuclideanSpace ℂ (Fin (d+1))) (sourcePerp b)
    (compressionOp b α) (sourcePerp_finrank b hb) w x₁ x₂ hx h₁ h₂
  exact radial_source_columns_from_basis α b t w v x₂ htri hoff hcoords
    (fun i => by simpa [b,hs] using normalizedSource_weight d t hpos i) hm

end SchoenbergStarter
