import PolynomialGeometry.CompressionDet

/-! The energy of a centered diagonal operator after removing its weighted
source direction.  We compute the full energy in unitary coordinates, then
remove precisely its first column and first row. -/

open scoped BigOperators Matrix
open Matrix PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

private theorem col_energy {m n : Type*} [Fintype m] (M : Matrix m n ℂ) (j : n) :
    ((∑ i, Complex.normSq (M i j) : ℝ) : ℂ) = (Mᴴ * M) j j := by
  simp only [Complex.ofReal_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.normSq_eq_conj_mul_self]

private theorem row_energy {m n : Type*} [Fintype n] (M : Matrix m n ℂ) (i : m) :
    ((∑ j, Complex.normSq (M i j) : ℝ) : ℂ) = (M * Mᴴ) i i := by
  simp only [Complex.ofReal_sum, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj]

private theorem energy_trace {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    ((∑ j, ∑ i, Complex.normSq (M i j) : ℝ) : ℂ) = (Mᴴ * M).trace := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl (fun j _ => col_energy M j)

private theorem conjugate_product {n : Type*} [Fintype n] [DecidableEq n]
    (U A B : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    (Uᴴ * A * U) * (Uᴴ * B * U) = Uᴴ * (A * B) * U := by
  calc
    _ = (Uᴴ * A) * (U * Uᴴ) * (B * U) := by simp only [Matrix.mul_assoc]
    _ = _ := by simp only [hU, Matrix.mul_one, Matrix.mul_assoc]

private theorem split_first_cross (d : ℕ) (f : Fin (d+1) → Fin (d+1) → ℝ)
    (h : f 0 0 = 0) :
    ∑ j, ∑ i, f i j =
       (∑ i, f i 0) + (∑ j, f 0 j) + ∑ j : Fin d, ∑ i : Fin d, f i.succ j.succ := by
  rw [Fin.sum_univ_succ (fun j => ∑ i, f i j), Fin.sum_univ_succ (f 0)]
  simp only [h, zero_add]
  rw [show (∑ j : Fin d, ∑ i, f i j.succ) =
      (∑ j : Fin d, f 0 j.succ) + ∑ j : Fin d, ∑ i : Fin d, f i.succ j.succ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => Fin.sum_univ_succ _)]
  ring

/-- In orthonormal coordinates for the complement of the unit source
column, the centered compression loses two weighted copies of the source
variance from the squared Frobenius norm.  The variables z are the source
positions after subtracting the weighted centroid. -/
theorem compression_frobenius (d : ℕ) (z b : Fin (d+1) → ℂ)
    (t : Fin (d+1) → ℝ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (b i) * Q i j = 0)
    (ht : ∀ i, star (b i) * b i = (t i : ℂ))
    (hc : ∑ i, (t i : ℂ) * z i = 0) :
    (∑ j, ∑ i, Complex.normSq ((Qᴴ * diagonal z * Q) i j)) =
      ∑ i, (1 - 2 * t i) * Complex.normSq (z i) := by
  let U := sourceCoordinates d b Q
  let M := Uᴴ * diagonal z * U
  let v : Fin (d+1) → ℂ := fun i => (Complex.normSq (z i) : ℂ)
  have hU : U * Uᴴ = 1 := Matrix.mul_eq_one_comm.mp (sourceCoordinates_unitary d b Q hb hQ hbQ)
  have hMstar : Mᴴ = Uᴴ * (diagonal z)ᴴ * U := by simp [M, Matrix.mul_assoc]
  have hDcol : (diagonal z)ᴴ * diagonal z = diagonal v := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Complex.normSq_eq_conj_mul_self.symm
  have hDrow : diagonal z * (diagonal z)ᴴ = diagonal v := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Complex.mul_conj _
  have hMc : Mᴴ * M = Uᴴ * diagonal v * U := by
    rw [hMstar, show M = Uᴴ * diagonal z * U from rfl, conjugate_product _ _ _ hU, hDcol]
  have hMr : M * Mᴴ = Uᴴ * diagonal v * U := by
    rw [hMstar, show M = Uᴴ * diagonal z * U from rfl, conjugate_product _ _ _ hU, hDrow]
  have hcoeff (a : Fin (d+1) → ℂ) :
      (Uᴴ * diagonal a * U) 0 0 = ∑ i, (t i : ℂ) * a i := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    change star (b i) * a i * b i = (t i : ℂ) * a i
    rw [← ht]
    ring
  have h0 : M 0 0 = 0 := (hcoeff z).trans hc
  have hfull : (∑ j, ∑ i, Complex.normSq (M i j)) = ∑ i, Complex.normSq (z i) := by
    apply Complex.ofReal_inj.mp
    rw [energy_trace, hMc, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal, Complex.ofReal_sum]
  have hnorm0 : (Uᴴ * diagonal v * U) 0 0 =
      ((∑ i, t i * Complex.normSq (z i) : ℝ) : ℂ) := by
    rw [hcoeff]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, v]
  have hcol : (∑ i, Complex.normSq (M i 0)) = ∑ i, t i * Complex.normSq (z i) := by
    apply Complex.ofReal_inj.mp
    rw [col_energy, hMc, hnorm0]
  have hrow : (∑ j, Complex.normSq (M 0 j)) = ∑ i, t i * Complex.normSq (z i) := by
    apply Complex.ofReal_inj.mp
    rw [row_energy, hMr, hnorm0]
  have hsplit := split_first_cross d (fun i j => Complex.normSq (M i j)) (by simp [h0])
  have hminor (i j : Fin d) : M i.succ j.succ = (Qᴴ * diagonal z * Q) i j :=
    congrFun (congrFun (sourceCoordinates_minor d z b Q) i) j
  simp only [hminor, hfull, hcol, hrow] at hsplit
  have hadd : (∑ i, (1-2*t i)*Complex.normSq (z i)) =
      (∑ i, Complex.normSq (z i)) - 2 * ∑ i, t i * Complex.normSq (z i) := by
    simp only [sub_mul, one_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  linarith

/-- Removing the centroid commutes with compression to orthonormal columns. -/
theorem compression_sub_center {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (a : m → ℂ) (c : ℂ) (Q : Matrix m n ℂ)
    (hQ : Qᴴ * Q = 1) :
    Qᴴ * diagonal (fun i => a i - c) * Q =
      Qᴴ * diagonal a * Q - diagonal (fun _ => c) := by
  rw [← diagonal_sub, ← smul_one_eq_diagonal, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hQ, smul_one_eq_diagonal]

/-- Frobenius energy with the centroid and source vector determined directly
by the input positions and arbitrary positive masses. -/
theorem positive_weight_compression_frobenius (d : ℕ) (a : Fin (d+1) → ℂ)
    (ν : Fin (d+1) → ℝ) (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hν : ∀ i, 0 < ν i) (hQ : Qᴴ * Q = 1)
    (hbQ : ∀ j, ∑ i, star (normalizedSource d ν i) * Q i j = 0) :
    let t := fun i => ν i / ∑ k, ν k
    let c := ∑ i, (t i : ℂ) * a i
    (∑ j, ∑ i, Complex.normSq ((Qᴴ * diagonal a * Q - diagonal (fun _ => c) : Matrix (Fin d) (Fin d) ℂ) i j)) =
      ∑ i, (1 - 2 * t i) * Complex.normSq (a i - c) := by
  intro t c
  rw [← compression_sub_center _ _ Q hQ]
  apply compression_frobenius d _ (normalizedSource d ν) t Q
    (normalizedSource_normalized d ν hν) hQ hbQ
  · intro i
    simpa only [t, Complex.ofReal_div] using normalizedSource_weight d ν hν i
  · have ht : ∑ i, t i = 1 := by
      dsimp [t]
      rw [← Finset.sum_div, div_self (ne_of_gt (totalMass_pos d ν hν))]
    have ht' : ∑ i, (t i : ℂ) = 1 := by exact_mod_cast ht
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht', one_mul]
    exact sub_self c


end SchoenbergStarter
