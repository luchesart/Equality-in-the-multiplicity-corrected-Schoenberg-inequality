import SchoenbergStarter.SimpleSchur

/-! A simple critical position at equality forces the distinct sources to lie
on a line through that position. The argument first singles out its zero-cost
fiber, then lifts a common eigenvector of a compression and its adjoint. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

/-- In an equality case every unit of energy in a singleton fiber would be
an additional allowance, so every off-diagonal entry of its column vanishes. -/
private theorem equality_singleton_column {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hQ : Qᴴ * Q = 1) (h : Fin d → ℂ)
    (hl : ∀ i j, α i * Q i j = b i * h j + (Q * H) i j)
    (j : Fin d) (w : ℂ) (hj : H j j = w)
    (hsimple : (Finset.univ.val.map (fun k => H k k)).count w = 1)
    (heq : correction α (Finset.univ.val.map (fun k => H k k)) = ∑ k, residualEnergy H k) :
    ∀ k, k ≠ j → H k j = 0 := by
  classical
  let diagV := fun i => H i i
  let bonus := fun z : ℂ => if z = w then residualEnergy H j else 0
  have hmem : w ∈ Finset.univ.image diagV := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have hset : Finset.univ.filter (fun k => diagV k = w) = {j} := by
    have hc : (Finset.univ.filter (fun k => diagV k = w)).card = 1 :=
      (count_diagonal_fiber diagV w).symm.trans hsimple
    obtain ⟨l, hsingle⟩ := Finset.card_eq_one.mp hc
    have hjmem : j ∈ Finset.univ.filter (fun k => diagV k = w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hsingle] at hjmem
    exact hsingle.trans (by rw [Finset.eq_of_mem_singleton hjmem])
  have hallow := correction_add_allowance_le α diagV (residualEnergy H) bonus (by
    intro z _
    by_cases hz : z = w
    · subst z
      simp [bonus, hset]
    · simpa [bonus,hz,diagV] using nearest_le_fiber_energy α b Q H hQ h hl z)
  have hbonus : (∑ z ∈ Finset.univ.image diagV, bonus z) = residualEnergy H j := by
    simp [bonus,hmem]
  rw [hbonus, show correction α (Finset.univ.val.map diagV) = _ from heq] at hallow
  have hzero : residualEnergy H j = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  intro k hk
  have hentry := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp
    hzero k (Finset.mem_univ k)
  have he := Complex.normSq_eq_zero.mp hentry
  simpa [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hk] using he

private theorem lift_diagonal_column {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ) (hb : ∑ i, star (b i)*b i=1)
    (hQ : Qᴴ * Q = 1) (hbQ : ∀ j,∑ i, star (b i)*Q i j=0)
    (j : Fin d) (w : ℂ)
    (hj : (Qᴴ * diagonal α * Q) j j=w)
    (hcol : ∀ k, k ≠ j → (Qᴴ * diagonal α * Q) k j = 0) :
    ∃ γ : ℂ, ∀ i, (α i-w)*Q i j = b i*γ := by
  obtain ⟨h,hl⟩ := lifted_column α b Q hb hQ hbQ
  refine ⟨h j, fun i => ?_⟩
  have hsingle : (Q * (Qᴴ * diagonal α * Q)) i j = Q i j * w := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j, hj]
    · intro k _ hk
      rw [hcol k hk, mul_zero]
    · simp
  have he := hl i j
  rw [hsingle] at he
  linear_combination he

/-- A reducing coordinate line for a diagonal compression supplies an ambient
equation for each of the two diagonal operators D and D*. -/
private theorem reducing_column_phase {d : ℕ} (α b : Fin (d+1) → ℂ)
    (Q : Matrix (Fin (d+1)) (Fin d) ℂ)
    (hb : ∑ i, star (b i)*b i=1) (hbn : ∀ i, b i ≠ 0)
    (hQ : Qᴴ * Q = 1) (hbQ : ∀ j,∑ i,star (b i)*Q i j=0)
    (j : Fin d) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hj : (Qᴴ * diagonal α * Q) j j=w)
    (hr : ∀ k, k ≠ j → (Qᴴ * diagonal α * Q) j k=0)
    (hcol : ∀ k, k ≠ j → (Qᴴ * diagonal α * Q) k j=0) :
    ∃ η : ℂ, ∀ i, star (α i-w)=η*(α i-w) := by
  classical
  have hadj : Qᴴ * diagonal (fun i => star (α i)) * Q = (Qᴴ * diagonal α * Q)ᴴ := by
    simp [Matrix.mul_assoc]
    rfl
  obtain ⟨γ,hγ⟩ := lift_diagonal_column α b Q hb hQ hbQ j w hj hcol
  obtain ⟨δ,hδ⟩ := lift_diagonal_column (fun i => star (α i)) b Q hb hQ hbQ j (star w)
    (by rw [hadj]; simp [hj]) (fun k hk => by rw [hadj]; simp [hr k hk])
  have hg : γ ≠ 0 := by
    intro hz
    have hcol0 (i) : Q i j = 0 := by
      have hi := hγ i
      rw [hz, mul_zero] at hi
      exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr (hsep i).symm)
    have hnorm := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => A j j) hQ
    simp [Matrix.mul_apply, hcol0] at hnorm
  refine ⟨δ/γ, fun i => ?_⟩
  have hq : Q i j ≠ 0 := by
    intro hz
    have hi := hγ i
    rw [hz,mul_zero] at hi
    exact (mul_ne_zero (hbn i) hg) hi.symm
  rw [star_sub, div_mul_eq_mul_div, eq_div_iff hg]
  apply mul_right_cancel₀ hq
  calc
    _ = ((star (α i)-star w) * Q i j) * γ := by ring
    _ = (b i * δ) * γ := by rw [hδ i]
    _ = δ * ((α i-w)*Q i j) := by rw [hγ i]; ring
    _ = _ := by ring


/-- At equality a simple zero of the grouped numerator forces a single
conjugation phase for all source displacements. In geometric terms the
sources lie on one line through that critical position. -/
theorem simple_equality_line {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1)
    (c : ℂ) (hc : ∑ i, (t i : ℂ) * (α i - c) = 0) (w : ℂ)
    (hsep : ∀ i, w ≠ α i)
    (hsimple : (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.count w = 1)
    (heq : correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
        (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
          (fun z => Complex.normSq (z-c))).sum)) :
    ∃ η : ℂ, ∀ i, star (α i-w)=η*(α i-w) := by
  classical
  let b := normalizedSource d t
  have hb : ∑ i, star (b i) * b i = 1 := normalizedSource_normalized d t hpos
  have hbn (i) : b i ≠ 0 := by
    have h : star (b i)*b i = (t i : ℂ) := by
      simpa [b,hs] using normalizedSource_weight d t hpos i
    intro hz
    have ht0 : (t i : ℂ) ≠ 0 := by exact_mod_cast (hpos i).ne'
    exact ht0 (by simpa [hz] using h.symm)
  obtain ⟨Q,j,hQ,hbQ,htri,hj,hrow⟩ :=
    schur_simple_source_columns α t hpos w (Multiset.count_pos.mp (by omega))
  obtain ⟨h,hl⟩ := lifted_column α b Q hb hQ hbQ
  let H := Qᴴ * diagonal α * Q
  have hroots := numerator_roots_diagonal α t hpos Q hQ hbQ htri
  have hsum := sum_residualEnergy α t hpos hs c hc Q hQ hbQ htri
  have hdiag : correction α (Finset.univ.val.map (fun k => H k k)) = ∑ k,residualEnergy H k :=
    (congrArg (correction α) hroots).symm.trans (heq.trans hsum.symm)
  rw [hroots] at hsimple
  exact reducing_column_phase α b Q hb hbn hQ hbQ j w hsep hj hrow
    (equality_singleton_column α b Q H hQ h hl j w hj hsimple hdiag)

end SchoenbergStarter
