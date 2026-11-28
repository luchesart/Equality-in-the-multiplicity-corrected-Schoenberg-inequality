import SchoenbergStarter.CoordinateEnergy
import SchoenbergStarter.Basis

/-! The row discarded by the source compression, the capacity left in each
ambient coordinate, and the normalization of a witness supported on a
selected set of Schur columns. -/

noncomputable section
open scoped BigOperators Matrix ComplexConjugate
open Matrix Complex PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

variable {d : ℕ}

/-- Row of coefficients of the source component of the diagonal operator. -/
def sourceRow (α b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (j : Fin d) : ℂ := ∑ i, star (b i) * (α i * Q i j)

/-- The usual column lifting uses precisely the row obtained by pairing with b. -/
theorem lifted_sourceRow (α b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) (i : Fin (d+1)) (j : Fin d) :
    α i * Q i j = b i * sourceRow α b Q j + (Q * (Qᴴ * diagonal α * Q)) i j := by
  let H := Qᴴ * diagonal α * Q
  obtain ⟨h, hl⟩ := lifted_column α b Q hb hQ hbQ
  have hortho : ∑ k, star (b k) * (Q * H) k j = 0 := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, hbQ, zero_mul, Finset.sum_const_zero]
  have hr : sourceRow α b Q j = h j := by
    unfold sourceRow
    change ∑ k, star (b k) * (α k * Q k j) = h j
    simp_rw [hl, mul_add]
    rw [Finset.sum_add_distrib, hortho, add_zero]
    simp only [← mul_assoc, ← Finset.sum_mul, hb, one_mul]
  simpa only [hr] using hl i j

/-- The removed component on any linear combination follows by matrix multiplication. -/
theorem sourceRow_mulVec (α b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (v : Fin d → ℂ) :
    ∑ j, sourceRow α b Q j * v j = ∑ i, star (b i) * (α i * (Q *ᵥ v) i) := by
  simp only [sourceRow, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

/-- The part of a row left for the compression is exactly one minus the
squared length of the source entry. -/
theorem source_row_capacity (b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) (i : Fin (d+1)) :
    (∑ j, normSq (Q i j)) + normSq (b i) = 1 := by
  let U := sourceCoordinates d b Q
  have hU : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp (sourceCoordinates_unitary d b Q hb hQ hbQ)
  have he := congrArg (fun T : Matrix (Fin (d+1)) (Fin (d+1)) ℂ => T i i) hU
  change ∑ j, U i j * star (U i j) = _ at he
  rw [Fin.sum_univ_succ] at he
  apply Complex.ofReal_injective
  simpa only [U, sourceCoordinates_zero, sourceCoordinates_succ, Complex.star_def,
    Complex.mul_conj, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_one,
    Matrix.one_apply_eq, add_comm] using he

section Restrict
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Keep only the selected column indices. -/
def restrictColumns (Q : Matrix I J ℂ) (s : Finset J) : Matrix I s ℂ := fun i j => Q i j.1

omit [Fintype J] in
theorem restrictColumns_gram (Q : Matrix I J ℂ) (hQ : Qᴴ * Q = 1) (s : Finset J) :
    (restrictColumns Q s)ᴴ * restrictColumns Q s = 1 := by
  ext j k
  have hh := congrArg (fun M : Matrix J J ℂ => M j.val k.val) hQ
  simpa [restrictColumns, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using hh

omit [DecidableEq J] in
private theorem sum_on_support {T : Type*} [AddCommMonoid T] (s : Finset J) (f : J → T)
    (hs : ∀ j, j ∉ s → f j = 0) : ∑ j : s, f j.val = ∑ j, f j := by
  rw [Finset.sum_coe_sort]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hs j hj)

omit [Fintype I] [DecidableEq J] in
theorem restrictColumns_mulVec (Q : Matrix I J ℂ) (s : Finset J) (v : J → ℂ)
    (hs : ∀ j, j ∉ s → v j = 0) :
    (restrictColumns Q s) *ᵥ (fun j : s => v j.val) = Q *ᵥ v := by
  funext i
  exact sum_on_support s (fun j => Q i j * v j) (fun j hj => by simp [hs j hj])

end Restrict

/-- A restriction uses at most the row capacity of the whole compression. -/
theorem restrictColumns_row_capacity (b : Fin (d+1) → ℂ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0) (s : Finset (Fin d)) (i : Fin (d+1)) :
    ∑ j, normSq (restrictColumns Q s i j) ≤ 1 - normSq (b i) := by
  change ∑ j : s, normSq (Q i j.val) ≤ _
  rw [Finset.sum_coe_sort s (fun j => normSq (Q i j)), ← source_row_capacity b Q hb hQ hbQ i, add_sub_cancel_right]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => normSq_nonneg _)

/-- Normalize the coordinates of an ambient source-orthogonal vector after
restricting to the columns supporting it. Orthogonality of the discarded
row to this witness is established by the ambient pairing with the
diagonal image. -/
theorem restricted_radial_witness (α b x : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (hQ : Qᴴ * Q = 1)
    (s : Finset (Fin d)) (v : Fin d → ℂ)
    (hs : ∀ j, j ∉ s → v j = 0) (hx : Q *ᵥ v = x)
    (hz : ∑ i, star (b i) * (α i * x i) = 0) (hpos : 0 < ∑ i, normSq (x i)) :
    ∃ u : s → ℂ, (∑ j, normSq (u j)) = 1 ∧
      (∑ j, sourceRow α b Q j.val * u j) = 0 ∧
      ∀ i, normSq ((restrictColumns Q s *ᵥ u) i) = normSq (x i) / ∑ k, normSq (x k) := by
  let L := Real.sqrt (∑ k, normSq (x k))
  have hLL : L * L = ∑ k, normSq (x k) := Real.mul_self_sqrt hpos.le
  have hsum : ∑ j : s, normSq (v j.val) = ∑ k, normSq (x k) := by
    rw [sum_on_support s (fun j => normSq (v j)) (fun j hj => by simp [hs j hj]),
      ← column_isometry_normSq Q hQ v, hx]
  refine ⟨fun j => v j.val / (L : ℂ), ?_, ?_, ?_⟩
  · simp only [map_div₀, Complex.normSq_ofReal, ← Finset.sum_div, hLL, hsum, div_self hpos.ne']
  · simp only [← mul_div_assoc, ← Finset.sum_div]
    rw [sum_on_support s (fun j => sourceRow α b Q j * v j) (fun j hj => by simp [hs j hj]),
      sourceRow_mulVec, hx, hz, zero_div]
  · intro i
    have hi := congrFun ((restrictColumns_mulVec Q s v hs).trans hx) i
    change ∑ j : s, restrictColumns Q s i j * v j.val = x i at hi
    change normSq (∑ j : s, restrictColumns Q s i j * (v j.val / (L : ℂ))) = _
    simp only [← mul_div_assoc, ← Finset.sum_div, hi, map_div₀, Complex.normSq_ofReal, hLL]

end SchoenbergStarter
