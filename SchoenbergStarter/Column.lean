import PolynomialGeometry.CompressionDet
import SchoenbergStarter.Nearest

/-! The contribution of a set of orthonormal columns, after subtracting one
rank-one term. No assumption on the matrix's eigenvalues is used here. -/
open scoped BigOperators Matrix ComplexConjugate
open Matrix Complex

namespace SchoenbergStarter

variable {ι J : Type*} [Fintype ι] [Fintype J]

private def energy {τ : Type*} [Fintype τ] (x : τ → ℂ) : ℝ := ∑ i, normSq (x i)
private noncomputable def coefficient (x u : J → ℂ) : ℂ := ∑ j, x j * conj (u j)

private lemma cast_energy {τ : Type*} [Fintype τ] (x : τ → ℂ) :
    (energy x : ℂ) = star x ⬝ᵥ x := by
  simp [energy, dotProduct, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]

/-- An isometry of columns preserves the sum of squared coordinate moduli. -/
theorem column_isometry_normSq [DecidableEq J] (Q : Matrix ι J ℂ)
    (hQ : Qᴴ * Q = 1) (v : J → ℂ) :
    (∑ i, normSq ((Q *ᵥ v) i)) = ∑ j, normSq (v j) := by
  change energy _ = energy _
  apply Complex.ofReal_injective
  rw [cast_energy, cast_energy, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hQ, Matrix.vecMul_one]

omit [Fintype J] in
private lemma column_norm [DecidableEq J] (Q : Matrix ι J ℂ)
    (hQ : Qᴴ * Q = 1) (j : J) : ∑ i, normSq (Q i j) = 1 := by
  have hd := congrArg (fun M : Matrix J J ℂ => M j j) hQ
  apply Complex.ofReal_injective
  simpa [Matrix.mul_apply, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self] using hd

/-- Express a possibly zero row as a scalar multiple of a unit row. -/
private lemma unit_direction [Nonempty J] (h : J → ℂ) :
    ∃ u : J → ℂ, ∃ k : ℂ, energy u = 1 ∧ ∀ j, h j = k * u j := by
  classical
  by_cases hz : h = 0
  · let j₀ : J := Classical.choice ‹Nonempty J›
    refine ⟨fun j => if j = j₀ then 1 else 0, 0, ?_, ?_⟩
    · simp [energy, apply_ite]
    · simp [hz]
  · have he : 0 < energy h := by
      obtain ⟨j, hj⟩ : ∃ j, h j ≠ 0 := by
        by_contra! hh
        exact hz (funext hh)
      exact Finset.sum_pos' (fun i _ => normSq_nonneg _) ⟨j, Finset.mem_univ _, normSq_pos.mpr hj⟩
    let s := Real.sqrt (energy h)
    have hs : 0 < s := Real.sqrt_pos.2 he
    have hss : s * s = energy h := by simpa [s, sq] using Real.sq_sqrt he.le
    refine ⟨fun j => h j / (s : ℂ), (s : ℂ), ?_, ?_⟩
    · change ∑ j, normSq (h j / (s : ℂ)) = 1
      simp_rw [map_div₀, Complex.normSq_ofReal]
      rw [← Finset.sum_div, hss]
      exact div_self he.ne'
    · intro j
      field_simp [ne_of_gt hs]

private lemma remove_one_direction (x u : J → ℂ) (hu : energy u = 1) (a d : ℂ) :
    (∑ j, normSq (a * x j - d * u j)) =
      normSq a * (energy x - normSq (coefficient x u)) +
        normSq (a * coefficient x u - d) := by
  have hcross :
      (∑ j, ((a * x j) * conj (d * u j)).re) =
        (a * coefficient x u * conj d).re := by
    rw [← Complex.re_sum]
    congr 1
    simp only [coefficient, Finset.mul_sum, Finset.sum_mul, map_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [normSq_sub, normSq_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hcross]
  change normSq a * energy x + normSq d * energy u - _ = _
  rw [hu]
  ring

/-- Every nonempty group of orthonormal columns retains all but one unit of
mass after a rank-one term is subtracted. The weights are indexed by the
original source coordinates. The hypothesis on the row sums holds whenever
the columns are an orthonormal subfamily of a unitary basis. -/
theorem block_column_weights [Nonempty J] [DecidableEq J]
    (Q : Matrix ι J ℂ) (hQ : Qᴴ * Q = 1)
    (hrow : ∀ i, (∑ j, normSq (Q i j)) ≤ 1)
    (a b : ι → ℂ) (h : J → ℂ) :
    ∃ q : ι → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧
      (∑ i, q i) = (Fintype.card J : ℝ) - 1 ∧
      (∑ i, q i * normSq (a i)) ≤
        ∑ i, ∑ j, normSq (a i * Q i j - b i * h j) := by
  classical
  obtain ⟨u,k,hu,hk⟩ := unit_direction h
  let c : ι → ℂ := fun i => coefficient (Q i) u
  let q : ι → ℝ := fun i => energy (Q i) - normSq (c i)
  have hsumc : ∑ i, normSq (c i) = 1 := by
    have hh := column_isometry_normSq Q hQ (fun j => conj (u j))
    simpa only [Matrix.mulVec, dotProduct, Complex.normSq_conj, ← hu, energy,
      c, coefficient] using hh
  refine ⟨q, ?_, ?_, ?_⟩
  · intro i
    constructor
    · have hh := remove_one_direction (Q i) u hu 1 (c i)
      have hnonneg : 0 ≤ ∑ j, normSq ((1 : ℂ) * Q i j - c i * u j) :=
        Finset.sum_nonneg (fun _ _ => normSq_nonneg _)
      rw [hh] at hnonneg
      simpa [q,c] using hnonneg
    · exact (sub_le_self _ (normSq_nonneg _)).trans (hrow i)
  · change ∑ i, (energy (Q i) - normSq (c i)) = _
    rw [Finset.sum_sub_distrib, hsumc]
    congr 1
    unfold energy
    rw [Finset.sum_comm]
    simp [column_norm Q hQ]
  · apply Finset.sum_le_sum
    intro i _
    simp_rw [hk, ← mul_assoc]
    rw [remove_one_direction (Q i) u hu (a i) (b i * k)]
    exact (mul_comm _ _).le.trans (le_add_of_nonneg_right (normSq_nonneg _))


/-- A row of any rectangular isometry has squared norm at most one. -/
theorem column_row_le_one [DecidableEq J] (Q : Matrix ι J ℂ)
    (hQ : Qᴴ * Q = 1) (i : ι) : (∑ j, normSq (Q i j)) ≤ 1 := by
  classical
  let v := fun j => conj (Q i j)
  let S := ∑ j, normSq (Q i j)
  have hv : (Q *ᵥ v) i = (S : ℂ) := by
    simp [Matrix.mulVec, dotProduct, v, S, Complex.mul_conj, Complex.ofReal_sum]
  have hle : normSq ((Q *ᵥ v) i) ≤ ∑ l, normSq ((Q *ᵥ v) l) :=
    Finset.single_le_sum (fun _ _ => normSq_nonneg _) (Finset.mem_univ i)
  rw [hv, Complex.normSq_ofReal, column_isometry_normSq Q hQ] at hle
  simp only [v, Complex.normSq_conj] at hle
  change S * S ≤ S at hle
  change S ≤ 1
  nlinarith [sq_nonneg (S - 1)]

omit [Fintype J] in
/-- Sum of nearest distances for any chosen set of columns. The estimate uses
the actual cardinality of the group, including empty and singleton groups. -/
theorem block_column_nearest [DecidableEq J] (Q : Matrix ι J ℂ)
    (hQ : Qᴴ * Q = 1) (s : Finset J) (a b : ι → ℂ) (h : J → ℂ) :
    Schoenberg.nearestSum (s.card - 1) (fun i => normSq (a i)) ≤
      ∑ j ∈ s, ∑ i, normSq (a i * Q i j - b i * h j) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  haveI : Nonempty s := hs.to_subtype
  let R : Matrix ι s ℂ := fun i j => Q i j.1
  have hR : Rᴴ * R = 1 := by
    ext j k
    have hh := congrArg (fun M : Matrix J J ℂ => M j.val k.val) hQ
    simpa [R, Matrix.mul_apply, Matrix.one_apply, Subtype.ext_iff] using hh
  obtain ⟨q,hq,hsum,hle⟩ :=
    block_column_weights R hR (column_row_le_one R hR) a b (fun j => h j.val)
  have hmass : (∑ i, q i) = ((s.card - 1 : ℕ) : ℝ) := by
    rw [hsum, Fintype.card_coe, Nat.cast_sub (Nat.succ_le_of_lt hs.card_pos)]
    simp
  refine (Schoenberg.nearestSum_le_weighted_of_mass _ _ q (fun i => (hq i).1)
    (fun i => (hq i).2) hmass).trans ?_
  rw [Finset.sum_comm] at hle
  rw [← Finset.sum_coe_sort s (fun j => ∑ i, normSq (a i * Q i j - b i * h j))]
  exact hle

end SchoenbergStarter
