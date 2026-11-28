import SchoenbergStarter.StepOne

/-! Root polynomials of translated regular polygons and equality for their powers. -/

open scoped BigOperators
open Polynomial PolynomialGeometry

noncomputable section
namespace SchoenbergStarter

private theorem polygonBase_monic (K : ℕ) (hK : 0 < K) (w B : ℂ) :
    ((X - C w) ^ K - C B).Monic := by
  simpa using (monic_X_pow_sub_C B hK.ne').comp_X_sub_C w

/-- K distinct roots with the same Kth power about a centre exhaust
the roots of the corresponding monic binomial. -/
theorem polygon_product_of_common_power {K : ℕ} (α : Fin K → ℂ) (hα : Function.Injective α)
    (w B : ℂ) (hK : 0 < K) (hp : ∀ i, (α i - w)^K = B) :
    (∏ i, (X - C (α i))) = (X - C w)^K - C B := by
  classical
  let q := (X - C w)^K - C B
  let s := Finset.univ.val.map α
  have hq : q.Monic := polygonBase_monic K hK w B
  have hcard : q.roots.card = K := by
    simp [card_roots_complex, q, natDegree_sub_C, natDegree_pow]
  have hle : s ≤ q.roots := by
    apply (Multiset.le_iff_subset (Multiset.Nodup.map hα Finset.univ.nodup)).mpr
    intro z hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    apply (mem_roots hq.ne_zero).mpr
    simpa [q, Polynomial.IsRoot] using sub_eq_zero.mpr (hp i)
  have hs := Multiset.eq_of_le_of_card_le hle (by simp [hcard, s])
  rw [← show (s.map (fun z : ℂ => X - C z)).prod = ∏ i, (X - C (α i)) by
    simp only [s, Multiset.map_map]; rfl]
  rw [hs]
  exact (eq_prod_roots_of_monic_of_splits_id hq (IsAlgClosed.splits q)).symm

/-- The prescribed constant root multiplicity turns the monic source product
into the claimed power of the translated binomial. -/
theorem polygon_factorization_of_common_power {K m : ℕ} (α : Fin K → ℂ)
    (hα : Function.Injective α) (w B A : ℂ) (hK : 0 < K)
    (hp : ∀ i, (α i - w)^K = B) :
    C A * Source.sourcePolynomial Finset.univ α (fun _ => m) =
      C A * ((X - C w)^K - C B)^m := by
  unfold Source.sourcePolynomial
  rw [Finset.prod_pow, polygon_product_of_common_power α hα w B hK hp]

/-- Undo the translation and scaling in the unit-circle moment argument.
The common binomial constant is the Kth power of any chosen nonzero displacement. -/
theorem polygon_factorization_of_unit_ratios {K m : ℕ} (α : Fin K → ℂ)
    (hα : Function.Injective α) (w A : ℂ) (i₀ : Fin K)
    (h₀ : α i₀ ≠ w) (hunit : ∀ i, ((α i - w) / (α i₀ - w)) ^ K = 1) :
    (α i₀ - w)^K ≠ 0 ∧
      C A * Source.sourcePolynomial Finset.univ α (fun _ => m) =
        C A * ((X - C w)^K - C ((α i₀ - w)^K))^m := by
  have hB := pow_ne_zero K (sub_ne_zero.mpr h₀)
  refine ⟨hB, polygon_factorization_of_common_power α hα w _ A (Nat.zero_lt_of_lt i₀.isLt) ?_⟩
  intro i
  exact (div_eq_one_iff_eq hB).mp (by simpa only [div_pow] using hunit i)

private theorem polygon_radius_sum (s : Multiset ℂ) (f : ℂ → ℝ) (R : ℝ)
    (hR : ∀ z ∈ s, f z = R) : (s.map f).sum = s.card * R := by
  rw [Multiset.map_congr rfl (g := fun _ => R) hR]
  simp [nsmul_eq_mul]

private theorem nearest_sum_constant {ι : Type*} [Fintype ι] (k : ℕ)
    (R : ℝ) (hk : k ≤ Fintype.card ι) :
    Schoenberg.nearestSum k (fun _ : ι => R) = k * R := by
  obtain ⟨s, hs, he, _⟩ := Schoenberg.nearestSum_spec k (fun _ : ι => R) hk
  simpa [hs, nsmul_eq_mul] using he

/-- Every nonzero multiple of a positive power of a translated regular-polygon
polynomial attains the corrected Schoenberg bound. -/
theorem polygon_polynomial_equality (K m : ℕ) (hK : 3 ≤ K) (hm : 0 < m)
    (w B A : ℂ) (hB : B ≠ 0) (hA : A ≠ 0) :
    polynomialDeficit (C A * ((X - C w)^K - C B)^m) =
    polynomialCorrection (C A * ((X - C w)^K - C B)^m) := by
  classical
  let L : ℂ[X] := X - C w
  let q : ℂ[X] := L^K - C B
  let p := C A * q ^ m
  change polynomialDeficit p = polynomialCorrection p
  have hK' : 0 < K := by omega
  have hK1 : K-1 ≠ 0 := by omega
  have hKC : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK'.ne'
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hl0 : L ≠ 0 := X_sub_C_ne_zero w
  have hq : q.Monic := polygonBase_monic K hK' w B
  have hdL : (L^K).natDegree = K := by simp [L, natDegree_pow]
  have hdq : q.natDegree = K := by rw [show q = L^K - C B from rfl, natDegree_sub_C, hdL]
  have hdp : p.natDegree = K*m := by simp [p, natDegree_C_mul hA, natDegree_pow, hdq, Nat.mul_comm]
  have hcq : q.roots.card = K := (card_roots_complex q).trans hdq
  have hroot (z : ℂ) (hz : z ∈ q.roots) : (z-w)^K = B := by
    apply sub_eq_zero.mp
    simpa [q, L, Polynomial.IsRoot] using isRoot_of_mem_roots hz
  have hsep (z : ℂ) (hz : z ∈ q.roots) : z ≠ w := by
    rintro rfl
    simpa [hK'.ne', hB.symm] using hroot z hz
  have hdq' : q.derivative = C (K : ℂ) * L ^ (K-1) := by
    simp [q, derivative_pow, L]
  have hnodup : q.roots.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    by_contra! hh
    have hmz : 1 < q.rootMultiplicity z := by simpa only [count_roots] using hh
    have he := ((one_lt_rootMultiplicity_iff_isRoot hq.ne_zero).mp hmz).2
    have hzw := hsep z (Multiset.count_pos.mp (by omega))
    simp [Polynomial.IsRoot, hdq', L, hKC, sub_ne_zero.mpr hzw] at he
  have hsum : q.roots.sum = (K:ℂ) * w := by
    have hdlpos : 0 < (L^K).natDegree := by rwa [hdL]
    have hdqpos : 0 < q.natDegree := by rwa [hdq]
    have hnext : q.nextCoeff = (L ^ K).nextCoeff := by
      rw [nextCoeff_of_natDegree_pos hdqpos, nextCoeff_of_natDegree_pos hdlpos,
        hdq, hdL, show q = L^K - C B from rfl, coeff_sub, coeff_C]
      simp [hK1]
    rw [(monic_X_sub_C w).nextCoeff_pow K, nextCoeff_X_sub_C, nsmul_eq_mul] at hnext
    rw [nextCoeff_eq_neg_sum_roots_of_monic_of_splits hq (IsAlgClosed.splits q)] at hnext
    linear_combination -hnext
  have hpr : p.roots = m • q.roots := by rw [show p = C A * q ^ m from rfl, roots_C_mul _ hA, roots_pow]
  have hc : rootCentroid p = w := by
    unfold rootCentroid
    rw [hpr, Multiset.sum_nsmul, nsmul_eq_mul, hsum, hdp, Nat.cast_mul]
    field_simp
  have hder : p.derivative.roots = (m-1) • q.roots + Multiset.replicate (K-1) w := by
    have hh : p.derivative = C (A * m * K) * (q^(m-1)*L^(K-1)) := by
      simp only [p, derivative_C_mul, derivative_pow, hdq', C_mul]
      ring
    rw [hh, roots_C_mul _ (mul_ne_zero (mul_ne_zero hA hmC) hKC),
      roots_mul (mul_ne_zero (pow_ne_zero _ hq.ne_zero) (pow_ne_zero _ hl0)), roots_pow, roots_pow]
    simp [L, Multiset.nsmul_singleton]
  have hmem (z : ℂ) : z ∈ p.roots ↔ z ∈ q.roots := by simp [hpr, Multiset.mem_nsmul, hm.ne']
  have hnp : p ≠ 0 := mul_ne_zero (C_ne_zero.mpr hA) (pow_ne_zero _ hq.ne_zero)
  have haway : p.eval w ≠ 0 := fun he => hsep w ((hmem w).mp ((mem_roots hnp).mpr he)) rfl
  have hgen : genuineCriticalRoots p = Multiset.replicate (K-1) w := by
    unfold genuineCriticalRoots
    rw [hder, Multiset.filter_add, Multiset.filter_eq_nil.mpr, zero_add, Multiset.filter_eq_self.mpr]
    · intro a ha
      exact Multiset.eq_of_mem_replicate ha ▸ haway
    · intro z hz
      exact not_not.mpr (isRoot_of_mem_roots ((hmem z).mpr (Multiset.mem_nsmul.mp hz).2))
  obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero (s := q.roots) (by
    intro h; rw [h, Multiset.card_zero] at hcq; omega)
  let R := Complex.normSq (u-w)
  have hR (z : ℂ) (hz : z ∈ q.roots) : Complex.normSq (z-w) = R := by
    have he := congrArg Complex.normSq ((hroot z hz).trans (hroot u hu).symm)
    simp only [map_pow] at he
    exact (pow_left_inj₀ (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hK'.ne').mp he
  have hsumR := polygon_radius_sum q.roots _ R hR
  rw [hcq] at hsumR
  have hvar : rootVariance p = R := by
    unfold rootVariance
    rw [hc, hpr, Multiset.map_nsmul, Multiset.sum_nsmul, hsumR, hdp, nsmul_eq_mul, Nat.cast_mul]
    have hkR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK'.ne'
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  have hcrit : (p.derivative.roots.map (fun z => Complex.normSq (z-w))).sum =
      ((m-1:ℕ):ℝ) * ((K:ℝ)*R) := by
    rw [hder, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul, hsumR]
    simp [nsmul_eq_mul]
  have hpcard : Fintype.card ↥p.roots.toFinset = K := by
    have hset : p.roots.toFinset = q.roots.toFinset := by ext z; simpa using hmem z
    simp [Fintype.card_coe, hset, Multiset.toFinset_card_of_nodup hnodup, hcq]
  have hcorr : polynomialCorrection p = ((K-2:ℕ):ℝ) * R := by
    unfold polynomialCorrection correction
    rw [hgen, Multiset.toFinset_replicate, if_neg hK1, Finset.sum_singleton]
    have he : (fun z : ↥p.roots.toFinset => Complex.normSq ((z:ℂ)-w)) = fun _ => R :=
      funext fun z => hR z ((hmem z).mp (Multiset.mem_toFinset.mp z.property))
    rw [he, Multiset.count_replicate, if_pos rfl, nearest_sum_constant]
    · congr 2
    · rw [hpcard]
      omega
  unfold polynomialDeficit
  rw [hc, hvar, hcrit, hcorr, hdp, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ K),
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_ofNat]
  ring

end SchoenbergStarter
