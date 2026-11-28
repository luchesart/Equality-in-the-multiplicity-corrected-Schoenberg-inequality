import SchoenbergStarter.Basis
import PolynomialGeometry.CompressionDet

/-! The first two generalized eigenvectors arising from a double zero of the genuine numerator. -/

noncomputable section
open scoped Matrix InnerProductSpace BigOperators
open Polynomial Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

variable {d : ℕ}

private theorem perp_of_vanishing (b x : Fin (d+1) → ℂ) (hz : ∑ i, star (b i) * x i = 0) :
    (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (d+1))) ∈ sourcePerp b := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
  simpa [EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm] using hz

private theorem projection_source_zero (b : Fin (d+1) → ℂ) :
    (sourcePerp b).orthogonalProjection (WithLp.toLp 2 b) = 0 := by
  apply Subtype.ext
  change (sourcePerp b).starProjection (WithLp.toLp 2 b) = 0
  apply Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _)
  rw [sub_zero]
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _)

/-- Construct the chain with its ambient coordinates. The only spectral input is
divisibility of the actual Cauchy numerator by the square of the chosen linear factor. -/
theorem source_double_chain (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (w : ℂ)
    (hsep : ∀ i, w ≠ α i)
    (hroot : (X - C w)^2 ∣ Source.numerator Finset.univ α (fun i => (t i : ℂ))) :
    let b := normalizedSource d t
    ∃ x₁ x₂ : sourcePerp b,
      x₁ ≠ 0 ∧ compressionOp b α x₁ = w • x₁ ∧
      compressionOp b α x₂ = w • x₂ + x₁ ∧
      (∀ i, x₁.val i = b i / (α i-w)) ∧
      (∀ i, x₂.val i = b i / (α i-w)^2) ∧
      (∑ i, star (b i) * (α i * x₂.val i)) = 0 := by
  classical
  let b := normalizedSource d t
  change ∃ x₁ x₂ : sourcePerp b, _
  have hb : ∀ i, star (b i) * b i = (t i : ℂ) := fun i => by
    simpa [b,hs] using normalizedSource_weight d t hpos i
  have hmass : Source.mass Finset.univ (fun i => (t i : ℂ)) ≠ 0 := by
    simp [Source.mass, ← Complex.ofReal_sum,hs]
  have hm := Source.moments_vanish_of_numerator_dvd Finset.univ α (fun i => (t i : ℂ)) w 2
    hmass (fun i _ => hsep i) hroot
  have m₁ := hm 0 (by decide)
  have m₂ := hm 1 (by decide)
  have sep (i) : α i - w ≠ 0 := sub_ne_zero.mpr (hsep i).symm
  let ξ₁ := fun i => b i / (α i-w)
  let ξ₂ := fun i => b i / (α i-w)^2
  have h₁ : (∑ i, star (b i) * ξ₁ i) = 0 := by
    simp only [ξ₁, ← mul_div_assoc,hb]
    simp only [Nat.zero_add,pow_one] at m₁
    simpa only [← neg_sub (w) (α _), div_neg, Finset.sum_neg_distrib, neg_eq_zero] using m₁
  have h₂ : (∑ i, star (b i) * ξ₂ i) = 0 := by
    simp only [ξ₂, ← mul_div_assoc,hb]
    simpa only [← neg_sub (w) (α _), neg_sq] using m₂
  let x₁ : sourcePerp b := ⟨WithLp.toLp 2 ξ₁,perp_of_vanishing b ξ₁ h₁⟩
  let x₂ : sourcePerp b := ⟨WithLp.toLp 2 ξ₂,perp_of_vanishing b ξ₂ h₂⟩
  have rel₁ (i) : α i * ξ₁ i = w * ξ₁ i + b i := by dsimp [ξ₁]; field_simp [sep i]; ring
  have rel₂ (i) : α i * ξ₂ i = w * ξ₂ i + ξ₁ i := by dsimp [ξ₁,ξ₂]; field_simp [sep i]; ring
  have d₁ : toEuclideanLin (diagonal α) x₁.val = w • x₁.val + WithLp.toLp 2 b := by
    ext i
    simpa [toEuclideanLin_apply, mulVec, dotProduct, diagonal, x₁] using rel₁ i
  have d₂ : toEuclideanLin (diagonal α) x₂.val = w • x₂.val + x₁.val := by
    ext i
    simpa [toEuclideanLin_apply, mulVec, dotProduct, diagonal, x₁,x₂] using rel₂ i
  refine ⟨x₁,x₂,?_,?_,?_,fun _ => rfl,fun _ => rfl,?_⟩
  · intro hx
    have hx0 := congrArg (fun v : sourcePerp b => v.val 0) hx
    change b 0 / (α 0 - w) = 0 at hx0
    have hb0 : b 0 = 0 := (div_eq_zero_iff.mp hx0).resolve_right (sep 0)
    have ht := hb 0
    simp [hb0] at ht
    exact (hpos 0).ne (by exact_mod_cast ht)
  · change (sourcePerp b).orthogonalProjection ((toEuclideanLin (diagonal α)) x₁.val) = _
    rw [d₁,map_add,map_smul, Submodule.orthogonalProjection_mem_subspace_eq_self, projection_source_zero,add_zero]
  · change (sourcePerp b).orthogonalProjection ((toEuclideanLin (diagonal α)) x₂.val) = _
    rw [d₂,map_add,map_smul]
    simp only [Submodule.orthogonalProjection_mem_subspace_eq_self]
  · change (∑ i, star (b i) * (α i * ξ₂ i)) = 0
    simp_rw [rel₂, mul_add]
    simp only [Finset.sum_add_distrib, h₁, add_zero]
    calc
      _ = ∑ i, w * (star (b i) * ξ₂ i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [← Finset.mul_sum,h₂,mul_zero]

end SchoenbergStarter
