import SchoenbergStarter.Column

/-! A unit vector in the kernel of the row removed from a block certifies that
every ambient coordinate retains at least the square of that vector's entry. -/
open scoped BigOperators Matrix ComplexConjugate
open Matrix Complex

namespace SchoenbergStarter
open private energy coefficient unit_direction remove_one_direction column_norm from SchoenbergStarter.Column

variable {ι J : Type*} [Fintype ι] [Fintype J]

private lemma unit_direction_in_kernel (h v : J → ℂ) (hj : 2 ≤ Fintype.card J)
    (hv : (∑ j, normSq (v j)) = 1) (hker : (∑ j, h j * v j) = 0) :
    ∃ u : J → ℂ, ∃ k : ℂ, energy u = 1 ∧ (∀ j, h j = k * u j) ∧
      (∑ j, u j * v j) = 0 := by
  classical
  letI : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp hj
  have normalize (r : J → ℂ) (hr : r ≠ 0) (hrv : (∑ j, r j * v j) = 0) :
      ∃ u : J → ℂ, ∃ k : ℂ, energy u = 1 ∧ (∀ j, r j = k * u j) ∧
        (∑ j, u j * v j) = 0 := by
    obtain ⟨u,k,hu,hk⟩ := unit_direction r
    have hk0 : k ≠ 0 := by
      intro hz
      apply hr
      ext j
      simp [hk,hz]
    refine ⟨u,k,hu,hk, ?_⟩
    simp_rw [hk, mul_assoc] at hrv
    rw [← Finset.mul_sum] at hrv
    exact (mul_eq_zero.mp hrv).resolve_left hk0
  by_cases hz : h = 0
  · obtain ⟨p, hp⟩ : ∃ j, v j ≠ 0 := by
      by_contra! hh
      simp [hh] at hv
    obtain ⟨l, hl⟩ := exists_ne p
    let r : J → ℂ := fun j => (if j = l then v p else 0) - (if j = p then v l else 0)
    have hr : r ≠ 0 := by
      intro hh
      have := congrFun hh l
      simp [r,hl,hp] at this
    have hrv : (∑ j, r j * v j) = 0 := by
      simp only [r, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
      simp [mul_comm]
    obtain ⟨u,k,hu,_,huv⟩ := normalize r hr hrv
    exact ⟨u,0,hu,fun j => by simp [hz],huv⟩
  · exact normalize h hz hker

/-- The energy of the row after projecting away u dominates its scalar
coordinate along any unit v annihilated by u. -/
private lemma retain_witness (x u v : J → ℂ) (hu : energy u = 1)
    (hv : (∑ j, normSq (v j)) = 1) (huv : (∑ j, u j * v j) = 0) :
    normSq (∑ j, x j * v j) ≤ energy x - normSq (coefficient x u) := by
  let c := coefficient x u
  let y := fun j => x j - c * u j
  let d := ∑ j, x j * v j
  have he : energy y = energy x - normSq c := by
    simpa [energy, y, c] using remove_one_direction x u hu 1 c
  have hy : coefficient y (fun j => conj (v j)) = d := by
    change (∑ j, (x j - c * u j) * conj (conj (v j))) = d
    simp only [starRingEnd_self_apply, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum, huv, mul_zero, sub_zero, d]
  have hc : energy (fun j => conj (v j)) = 1 := by simpa [energy] using hv
  have hn : 0 ≤ ∑ j, normSq (1 * y j - d * conj (v j)) := Finset.sum_nonneg (fun _ _ => normSq_nonneg _)
  rw [remove_one_direction y _ hc 1 d, hy, he] at hn
  simpa using hn

/-- If a unit vector v lies in the kernel of the row h, the residual group
keeps at least |(Qv)ᵢ|² in every coordinate. The orthogonal source direction b
also gives the upper bound 1−|bᵢ|². -/
theorem block_column_witness_weights [DecidableEq J]
    (Q : Matrix ι J ℂ) (hQ : Qᴴ * Q = 1)
    (a b : ι → ℂ) (h v : J → ℂ) (hcard : 2 ≤ Fintype.card J)
    (hrow : ∀ i, (∑ j, normSq (Q i j)) ≤ 1 - normSq (b i))
    (hv : (∑ j, normSq (v j)) = 1) (hker : (∑ j, h j * v j) = 0) :
    ∃ q : ι → ℝ, (∀ i, normSq ((Q *ᵥ v) i) ≤ q i ∧ q i ≤ 1 - normSq (b i)) ∧
      (∑ i, q i) = (Fintype.card J : ℝ) - 1 ∧
      (∑ i, q i * normSq (a i)) ≤
        ∑ i, ∑ j, normSq (a i * Q i j - b i * h j) := by
  classical
  obtain ⟨u,k,hu,hk,huv⟩ := unit_direction_in_kernel h v hcard hv hker
  let c : ι → ℂ := fun i => coefficient (Q i) u
  let q : ι → ℝ := fun i => energy (Q i) - normSq (c i)
  have hsumc : ∑ i, normSq (c i) = 1 := by
    have hh := column_isometry_normSq Q hQ (fun j => conj (u j))
    simpa only [Matrix.mulVec, dotProduct, Complex.normSq_conj, ← hu, energy,
      c, coefficient] using hh
  refine ⟨q, fun i => ⟨retain_witness (Q i) u v hu hv huv,
    (sub_le_self _ (normSq_nonneg _)).trans (hrow i)⟩, ?_, ?_⟩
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

end SchoenbergStarter
