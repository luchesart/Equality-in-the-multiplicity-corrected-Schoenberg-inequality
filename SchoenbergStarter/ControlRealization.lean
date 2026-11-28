import SchoenbergStarter.Basis
import SchoenbergStarter.PolygonConverse
import PolynomialGeometry.PolynomialRecovery

/-! Transfer functions and the output-nulling feedback for the diagonal realization. -/

open scoped BigOperators Matrix InnerProductSpace
open Polynomial Matrix PolynomialGeometry

noncomputable section
namespace SchoenbergStarter.Control

variable {d : ℕ}

abbrev State (d : ℕ) := EuclideanSpace ℂ (Fin (d+1))

/-- The measured output and one sampling step of the single-input, single-output plant. -/
def output (b : Fin (d+1) → ℂ) (x : State d) : ℂ := inner ℂ (WithLp.toLp 2 b) x

def stateStep (b α : Fin (d+1) → ℂ) (x : State d) (u : ℂ) : State d :=
  toEuclideanLin (diagonal α) x + u • WithLp.toLp 2 b

theorem zero_output_iff (b : Fin (d+1) → ℂ) (x : State d) :
    output b x = 0 ↔ x ∈ sourcePerp b :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.symm

private theorem output_self {b : Fin (d+1) → ℂ} (hb : ∑ i, star (b i) * b i = 1) :
    output b (WithLp.toLp 2 b) = 1 := by
  simpa [output, EuclideanSpace.inner_toLp_toLp, dotProduct, mul_comm] using hb

/-- There is exactly one input making the next output vanish. -/
theorem zeroing_input_iff (b α : Fin (d+1) → ℂ) (hb : ∑ i, star (b i)*b i = 1)
    (x : State d) (u : ℂ) :
    output b (stateStep b α x u) = 0 ↔ u = -output b (toEuclideanLin (diagonal α) x) := by
  have hu := output_self hb
  unfold output at hu ⊢
  rw [stateStep, inner_add_right, inner_smul_right, hu, mul_one]
  constructor <;> intro h <;> linear_combination h

/-- On the zero-output space the resulting state is the actual orthogonal compression. -/
theorem zero_dynamics_eq_compression (b α : Fin (d+1) → ℂ)
    (hb : ∑ i, star (b i)*b i = 1) (x : sourcePerp b) :
    stateStep b α x.val (-output b (toEuclideanLin (diagonal α) x.val)) =
      (compressionOp b α x).val := by
  let v := toEuclideanLin (diagonal α) x.val
  change v + (-output b v) • WithLp.toLp 2 b = (sourcePerp b).starProjection v
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · apply (zero_output_iff b _).mp
    exact (zeroing_input_iff b α hb x.val _).mpr rfl
  · rw [sub_add_cancel_left, neg_smul, neg_neg]
    apply Submodule.le_orthogonal_orthogonal _
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Away from the poles the resolvent of the diagonal state map is diagonal with
the reciprocal displacements as entries. -/
theorem diagonal_resolvent (α : Fin (d+1) → ℂ) (z : ℂ) (hz : ∀ i, z ≠ α i) :
    (z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α)⁻¹ =
      diagonal (fun i => (z - α i)⁻¹) := by
  have he : z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α =
      diagonal (fun i => z - α i) := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.diagonal, Matrix.smul_apply]
  rw [he]
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply, Matrix.diagonal, sub_ne_zero.mpr (hz _)]

/-- The state-space transfer function equals the finite Cauchy transform, with
the precise positive real weights of the paper. -/
theorem normalized_transfer (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (ht : ∑ i, t i = 1) (z : ℂ) (hz : ∀ i, z ≠ α i) :
    let b := CompressionDet.normalizedSource d t
    output b (toEuclideanLin ((z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α)⁻¹)
      (WithLp.toLp 2 b)) = Source.sourceFunction Finset.univ α (fun i => (t i : ℂ)) z := by
  intro b
  rw [diagonal_resolvent α z hz]
  simp only [output, EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Source.sourceFunction]
  apply Finset.sum_congr rfl
  intro i _
  have hw := CompressionDet.normalizedSource_weight d t hpos i
  have hbi : star (b i) * b i = (t i : ℂ) := by simpa [b,ht] using hw
  change (z - α i)⁻¹ * b i * star (b i) = _
  rw [← hbi]
  ring

/-- With integer multiplicities the same plant has transfer p′/(n p), for the
actual polynomial with arbitrary nonzero leading coefficient and n its degree. -/
theorem polynomial_transfer (α : Fin (d+1) → ℂ) (m : Fin (d+1) → ℕ)
    (hm : ∀ i, 0 < m i) (a : ℂ) (ha : a ≠ 0) (z : ℂ) (hz : ∀ i, z ≠ α i) :
    let p := C a * Source.sourcePolynomial Finset.univ α m
    let b := CompressionDet.normalizedSource d (rootWeight m)
    output b (toEuclideanLin ((z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α)⁻¹)
      (WithLp.toLp 2 b)) = p.derivative.eval z / (p.natDegree * p.eval z) := by
  dsimp only
  rw [normalized_transfer α _ (rootWeight_pos m hm) (sum_rootWeight m hm) z hz,
    source_degree α m a ha, derivative_C_mul, eval_mul, eval_mul, eval_C]
  let P := Source.sourcePolynomial Finset.univ α m
  have hP : P.eval z ≠ 0 := by
    simp only [P,Source.sourcePolynomial, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hz i))
  have hlog := PolynomialRecovery.logarithmic_derivative_of_identity α (fun i => (m i : ℂ)) P
    (PolynomialRecovery.integer_source_polynomial α m hm).2 z hP hz
  have hs : (((∑ i, m i) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty).ne'
  change (∑ i, (rootWeight m i : ℂ) / (z-α i)) = a * P.derivative.eval z / (_ * (a * P.eval z))
  calc
    _ = (∑ i, (m i : ℂ) / (z-α i)) / (((∑ i, m i) : ℕ) : ℂ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      simp only [rootWeight, Complex.ofReal_div, Complex.ofReal_natCast]
      ring
    _ = _ := by rw [← hlog]; field_simp

/-- Equal residues make the reduced transfer numerator the monic normalization
of the derivative of the simple-pole support polynomial. -/
theorem equal_residue_numerator (α : Fin (d+1) → ℂ) :
    Source.numerator Finset.univ α (fun _ => (d+1 : ℂ)⁻¹) =
      C (d+1 : ℂ)⁻¹ * (Source.support Finset.univ α).derivative := by
  have hk : (d+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hm : Source.mass Finset.univ (fun _ : Fin (d+1) => (d+1 : ℂ)⁻¹) = 1 := by
    simp [Source.mass, nsmul_eq_mul, hk]
  have hd := Source.derivative_sourcePolynomial (𝕜 := ℂ) Finset.univ α (fun _ => 1)
    (by simp)
  simp [Source.sourcePolynomial, Source.inheritedFactor] at hd
  rw [Source.numerator, hm]
  change C (1 : ℂ)⁻¹ * Source.rawNumerator _ _ _ =
    C (d+1 : ℂ)⁻¹ * (∏ i, (X - C (α i))).derivative
  rw [hd]
  simp [Source.rawNumerator, Finset.mul_sum]

/-- For distinct poles of equal mass, all finite transfer zeros coincide at the
specified point precisely when the monic pole polynomial is the translated
regular-polygon binomial. Both sides refer to the original pole coordinates. -/
theorem equal_residue_coalescence_iff {d : ℕ} (hd : 0 < d) (α : Fin (d+1) → ℂ)
    (hα : Function.Injective α) (w : ℂ) :
    (Source.numerator Finset.univ α (fun _ => (d+1 : ℂ)⁻¹)).roots = Multiset.replicate d w ↔
      ∃ B : ℂ, B ≠ 0 ∧ Source.support Finset.univ α = (X-C w)^(d+1) - C B := by
  classical
  let Q := Source.support Finset.univ α
  let N := Source.numerator Finset.univ α (fun _ => (d+1 : ℂ)⁻¹)
  let P : ℂ[X] := (X-C w)^(d+1)
  change N.roots = _ ↔ ∃ B : ℂ, B ≠ 0 ∧ Q = P - C B
  have hk : (d+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hm : Source.mass Finset.univ (fun _ : Fin (d+1) => (d+1 : ℂ)⁻¹) = 1 := by
    simp [Source.mass, nsmul_eq_mul, hk]
  have hn : N.Monic := (Source.numerator_isMonicOfDegree _ α _ (hm.trans_ne one_ne_zero)).monic
  have hN : N = C (d+1 : ℂ)⁻¹ * Q.derivative := equal_residue_numerator α
  have hscale : C (d+1 : ℂ) * N = Q.derivative := by
    rw [hN, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hk, C_1, one_mul]
  have hP : P.derivative = C (d+1 : ℂ) * (X-C w)^d := by simp [P, derivative_pow]
  constructor
  · intro hroots
    have hpow : N = (X-C w)^d := by
      have h := eq_prod_roots_of_monic_of_splits_id hn (IsAlgClosed.splits N)
      rwa [hroots, Multiset.map_replicate, Multiset.prod_replicate] at h
    have hdif : (P-Q).derivative = 0 := by rw [derivative_sub, hP, ← hscale, hpow, sub_self]
    have hconst := eq_C_of_derivative_eq_zero hdif
    let B := (P-Q).coeff 0
    have hQP : Q = P-C B := by
      change Q = P - C ((P-Q).coeff 0)
      rw [← hconst]
      abel
    refine ⟨B, ?_, hQP⟩
    intro hz
    have hsame (i : Fin (d+1)) : α i = w := by
      have hr : Q.eval (α i) = 0 := Source.support_eval_at_source _ _ (Finset.mem_univ i)
      rw [hQP, hz] at hr
      simpa [P, sub_eq_zero] using hr
    have hidx := hα ((hsame 0).trans (hsame (Fin.last d)).symm)
    have := congrArg Fin.val hidx
    simp at this
    omega
  · rintro ⟨B, _, hQ⟩
    have hpow : N = (X-C w)^d := by
      rw [hN, hQ, derivative_sub, derivative_C, sub_zero, hP, ← mul_assoc, ← C_mul,
        inv_mul_cancel₀ hk, C_1, one_mul]
    rw [hpow, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]

end SchoenbergStarter.Control
