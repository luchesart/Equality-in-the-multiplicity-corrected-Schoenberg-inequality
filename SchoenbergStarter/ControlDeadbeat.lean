import SchoenbergStarter.PolygonConverse
import SchoenbergStarter.Basis
import PolynomialGeometry.CompressionDet
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! Exact settling time on the zero-output state space of an equally weighted pole polygon.
The proof applies to any ordering of the vertices and any nonzero complex scale. -/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open Polynomial PolynomialGeometry PolynomialGeometry.CompressionDet Matrix

namespace SchoenbergStarter.Control

/-- The input vector for uniform residues, normalized to have squared norm one. -/
def uniformInput (d : ℕ) : Fin (d+1) → ℂ := normalizedSource d (fun _ => 1)

private theorem polygon_numerator {d : ℕ} (α : Fin (d+1) → ℂ) (hα : Function.Injective α)
    (B : ℂ) (hpow : ∀ i, α i ^ (d+1) = B) :
    Source.numerator Finset.univ α (fun _ => (1:ℂ)) = X^d := by
  have hprod := polygon_product_of_common_power α hα 0 B (by omega) (by simpa using hpow)
  simp only [map_zero, sub_zero] at hprod
  have he := Source.derivative_sourcePolynomial Finset.univ α (fun _ => 1) (by simp)
  simp only [Source.sourcePolynomial, pow_one, Source.inheritedFactor, Nat.cast_one,
    Nat.sub_self, pow_zero, Finset.prod_const_one, mul_one] at he
  rw [hprod, derivative_sub, derivative_C, sub_zero] at he
  simp only [derivative_X_pow, Nat.add_sub_cancel] at he
  have hm : Source.mass Finset.univ (fun _ : Fin (d+1) => (1 : ℂ)) = ((d+1 : ℕ) : ℂ) := by
    simp [Source.mass]
  rw [Source.numerator, ← he, hm, ← mul_assoc, ← C_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), map_one, one_mul]

private theorem polygon_compression_charpoly {d : ℕ} (α : Fin (d+1) → ℂ)
    (hα : Function.Injective α) (B : ℂ) (hpow : ∀ i, α i ^ (d+1) = B) :
    (compressionOp (uniformInput d) α).charpoly = X^d := by
  classical
  let b := uniformInput d
  have hb := normalizedSource_normalized d (fun _ => 1) (by simp)
  let v := (stdOrthonormalBasis ℂ (sourcePerp b)).reindex (finCongr (sourcePerp_finrank b hb))
  rw [← LinearMap.charpoly_toMatrix (compressionOp b α) v.toBasis, compressionOp_toMatrix,
    positive_weight_compression_charpoly d α (fun _ => 1) _ (by simp)
      (basisColumns_gram v) (basisColumns_orthogonal v)]
  simpa using polygon_numerator α hα B hpow

/-- For a centered regular polygon with nonzero radius, the compressed diagonal map
has nilpotency index exactly the number of poles minus one. The second conclusion
gives a starting state that still has not settled one sampling step earlier. -/
theorem centered_polygon_deadbeat {d : ℕ} (hd : 0 < d) (α : Fin (d+1) → ℂ)
    (hα : Function.Injective α) (B : ℂ) (hB : B ≠ 0) (hpow : ∀ i, α i ^ (d+1) = B) :
    let b := uniformInput d
    let H := compressionOp b α
    H ^ d = 0 ∧ ∃ x : sourcePerp b, (H ^ (d-1)) x ≠ 0 := by
  classical
  let b := uniformInput d
  let H := compressionOp b α
  change H ^ d = 0 ∧ ∃ x : sourcePerp b, (H ^ (d-1)) x ≠ 0
  have hc := LinearMap.aeval_self_charpoly H
  rw [polygon_compression_charpoly α hα B hpow] at hc
  refine ⟨by simpa using hc, ?_⟩
  have hnonzero (i) : α i ≠ 0 := by
    intro hi
    exact hB (by simpa [hi] using (hpow i).symm)
  have hcard : (d:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hn := polygon_numerator α hα B hpow
  have hw := Source.moments_vanish_of_numerator_dvd Finset.univ α (fun _ => (1:ℂ))
    0 d (by simpa [Source.mass] using hcard) (fun i _ => (hnonzero i).symm) (by simp [hn])
  have moment (k : ℕ) (hk : k < d) : ∑ i, 1 / α i ^ (k+1) = 0 := by
    have h := hw k hk
    simp only [zero_sub] at h
    calc
      _ = ∑ i, ((-1:ℂ)^(k+1)) * (1 / (-α i)^(k+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [neg_eq_neg_one_mul (α i), mul_pow]
        field_simp [hnonzero]
      _ = 0 := by rw [← Finset.mul_sum, h, mul_zero]
  let u (k : ℕ) : EuclideanSpace ℂ (Fin (d+1)) :=
    WithLp.toLp 2 (fun i => b i / α i ^ (k+1))
  have mem (k : ℕ) (hk : k < d) : u k ∈ sourcePerp b := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, (b i / α i^(k+1)) * star (b i)) = 0
    have hb (i) : star (b i) * b i = ((d+1 : ℕ) : ℂ)⁻¹ := by
      simpa [b,uniformInput] using normalizedSource_weight d (fun _ => 1) (by simp) i
    calc
      _ = ∑ i, ((d+1 : ℕ):ℂ)⁻¹ * (1 / α i^(k+1)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hb i]
        ring
      _ = 0 := by rw [← Finset.mul_sum, moment k hk, mul_zero]
  let x (k : ℕ) (hk : k < d) : sourcePerp b := ⟨u k, mem k hk⟩
  have step (k : ℕ) (hk : k+1 < d) : H (x (k+1) hk) = x k (by omega) := by
    have he : toEuclideanLin (diagonal α) (u (k+1)) = u k := by
      ext i
      change (toEuclideanLin (diagonal α) (u (k+1))) i = b i / α i ^ (k+1)
      simp [toEuclideanLin_apply, mulVec, dotProduct, diagonal, u]
      rw [pow_succ (α i) (k+1)]
      field_simp [hnonzero]
    change (sourcePerp b).orthogonalProjection ((toEuclideanLin (diagonal α)) (u (k+1))) = _
    rw [he]
    exact Submodule.orthogonalProjection_mem_subspace_eq_self (x k (by omega))
  have reaches (k : ℕ) (hk : k < d) : (H^k) (x k hk) = x 0 hd := by
    induction k with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, step n hk, ih (by omega)]
  have htop : d-1 < d := by omega
  refine ⟨x (d-1) htop, ?_⟩
  rw [reaches (d-1) htop]
  intro hz
  have h := congrArg (fun v : sourcePerp b => v.val 0) hz
  have hb : b 0 ≠ 0 := by
    have hp := normalizedSource_weight d (fun _ => 1) (by simp) 0
    change star (b 0) * b 0 = _ at hp
    intro he
    simp [he] at hp
    exact hcard hp.symm
  change b 0 / (α 0)^1 = 0 at h
  exact (div_ne_zero hb (pow_ne_zero 1 (hnonzero 0))) h

end SchoenbergStarter.Control
