import SchoenbergStarter.PolygonMetric

/-! Recover a regular root support from the turns of an ordered boundary.
The support has its ordinary finite-set meaning, independent of its initial
vertex or its labelling. The edge recurrence is required only inside the
finite boundary chain. -/

noncomputable section

namespace SchoenbergStarter.PolygonMetric

/-- The finite support of an ordered K-edge polygon, omitting the repeated endpoint. -/
def boundaryVertices (K : ℕ) (v : ℕ → ℂ) : Finset ℂ := (Finset.range K).image v

/-- Equal successive edge rotations by 2π/K force the standard vertex
coordinates, with a nonzero scale determined by the first edge. -/
theorem regularVertex_of_edge_turns {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hfirst : v 1 ≠ v 0)
    (hturn : ∀ j : ℕ, j+2 ≤ K →
      v (j+2)-v (j+1) = step K * (v (j+1)-v j)) :
    ∃ w a : ℂ, a ≠ 0 ∧ ∀ j : ℕ, j ≤ K → v j = regularVertex K w a j := by
  let a := (v 1-v 0) / (step K-1)
  have hd : step K - 1 ≠ 0 := sub_ne_zero.mpr ((step_primitive (by omega : K ≠ 0)).ne_one (by omega))
  have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hfirst) hd
  have he : a * (step K-1) = v 1-v 0 := div_mul_cancel₀ _ hd
  have edge (j : ℕ) (hj : j+1 ≤ K) : v (j+1)-v j = (v 1-v 0) * step K ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [hturn j (by omega), ih (by omega), pow_succ]
      ring
  refine ⟨v 0-a, a, ha, ?_⟩
  intro j hj
  induction j with
  | zero => simp [regularVertex]
  | succ j ih =>
    have h := edge j (by omega)
    rw [← he] at h
    rw [show v (j+1) = v j + a*(step K-1)*step K^j by linear_combination h,
      ih (by omega)]
    simp only [regularVertex, pow_succ]
    ring

/-- The regular coordinates are distinct until the chain closes. -/
theorem regularVertex_injOn {K : ℕ} (hK : K ≠ 0) (w a : ℂ) (ha : a ≠ 0) :
    Set.InjOn (regularVertex K w a) (Finset.range K : Set ℕ) := by
  intro i hi j hj eqv
  have ab : a * step K^i = a * step K^j := add_left_cancel eqv
  exact (step_primitive hK).pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    (mul_left_cancel₀ ha ab)

/-- A regular K-gon has K distinct vertices at nonzero scale. -/
theorem card_regular_boundary {K : ℕ} (hK : K ≠ 0) (w a : ℂ) (ha : a ≠ 0) :
    (boundaryVertices K (regularVertex K w a)).card = K := by
  unfold boundaryVertices
  rw [Finset.card_image_of_injOn (regularVertex_injOn hK w a ha), Finset.card_range]

/-- The common-power condition that appears in the grouped equality theorem. -/
theorem regularVertex_common_power {K : ℕ} (hK : K ≠ 0) (w a : ℂ) (j : ℕ) :
    (regularVertex K w a j - w)^K = a^K := by
  have hp : (step K^j)^K=1 := by
    rw [←pow_mul, Nat.mul_comm, pow_mul, (step_primitive hK).pow_eq_one, one_pow]
  simp [regularVertex,mul_pow,hp]

/-- A finite K-element support with a common nonzero K-th power about a
centre is exactly the support of a positively ordered regular K-gon. -/
theorem commonPower_iff_regularBoundary {K : ℕ} (hK : K ≠ 0) (s : Finset ℂ)
    (hs : s.card=K) :
    (∃ w B : ℂ, B ≠ 0 ∧ ∀ z ∈ s, (z-w)^K = B) ↔
      ∃ w a : ℂ, a ≠ 0 ∧ s = boundaryVertices K (regularVertex K w a) := by
  constructor
  · rintro ⟨w,B,hB,hpow⟩
    have hcard : 0 < s.card := by omega
    obtain ⟨z₀,hz₀⟩ := Finset.card_pos.mp hcard
    let a := z₀-w
    have hap : a^K = B := hpow _ hz₀
    have ha : a ≠ 0 := fun hf => hB (by simpa [hf, zero_pow hK] using hap.symm)
    refine ⟨w, a, ha, Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · intro z hz
      have hratio : ((z-w)/a)^K=1 := by rw [div_pow, hpow _ hz, hap, div_self hB]
      letI : NeZero K := ⟨hK⟩
      obtain ⟨j,hj,hjz⟩ := (step_primitive hK).eq_pow_of_pow_eq_one hratio
      apply Finset.mem_image.mpr
      refine ⟨j,Finset.mem_range.mpr hj,?_⟩
      simp only [regularVertex,hjz]
      field_simp
      ring
    · rw [card_regular_boundary hK w a ha, hs]
  · rintro ⟨w,a,ha,rfl⟩
    refine ⟨w,a^K,pow_ne_zero _ ha,?_⟩
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact regularVertex_common_power hK w a j

/-- Transfer the regular-polygon equality to an arbitrary boundary with the
same vertices up to and including the closing vertex. -/
theorem metric_equality_of_regularVertex {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (w a : ℂ) (hv : ∀ j : ℕ, j ≤ K → v j = regularVertex K w a j) :
    orderedPerimeter K v ^ 2 = 4*K*Real.tan (Real.pi/K)*signedArea K v := by
  have per : orderedPerimeter K v = orderedPerimeter K (regularVertex K w a) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hv (j+1) (by omega), hv j (by omega)]
  have area : signedArea K v = signedArea K (regularVertex K w a) := by
    unfold signedArea
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hv (j+1) (by omega), hv j (by omega)]
  rw [per,area,regularPolygon_metric_equality hK]

end SchoenbergStarter.PolygonMetric
