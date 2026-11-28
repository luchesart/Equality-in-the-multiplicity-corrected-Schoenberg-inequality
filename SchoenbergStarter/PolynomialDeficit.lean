import PolynomialGeometry.PolynomialRecovery

/-! Transfer between a polynomial derivative, with all roots counted, and its
grouped numerator for normalized positive root multiplicities. -/
noncomputable section
open scoped BigOperators
open Polynomial
open PolynomialGeometry

namespace SchoenbergStarter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relative multiplicity of one of the distinct roots. -/
def rootWeight (m : ι → ℕ) (i : ι) : ℝ := (m i : ℝ) / ((∑ j, m j : ℕ) : ℝ)

omit [DecidableEq ι] in
private theorem total_ne_zero [Nonempty ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    (∑ i, m i) ≠ 0 :=
  (Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty).ne'

omit [DecidableEq ι] in
theorem rootWeight_pos [Nonempty ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) (i : ι) :
    0 < rootWeight m i := by
  unfold rootWeight
  exact div_pos (by exact_mod_cast hm i)
    (by exact_mod_cast Nat.pos_of_ne_zero (total_ne_zero m hm))

omit [DecidableEq ι] in
theorem sum_rootWeight [Nonempty ι] (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    ∑ i, rootWeight m i = 1 := by
  have hn : (((∑ i, m i) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast total_ne_zero m hm
  simpa only [rootWeight, ← Finset.sum_div, ← Nat.cast_sum] using div_self hn

private theorem normalized_numerator_eq [Nonempty ι]
    (α : ι → ℂ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ)) =
    Source.numerator Finset.univ α (fun i => (m i : ℂ)) := by
  have hweight : Source.mass Finset.univ (fun i => (rootWeight m i : ℂ)) = 1 := by
    unfold Source.mass
    rw [← Complex.ofReal_sum, sum_rootWeight m hm, Complex.ofReal_one]
  rw [Source.numerator, hweight, inv_one, C_1, one_mul, Source.numerator]
  unfold Source.rawNumerator Source.mass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc, ← C_mul]
  simp [rootWeight, div_eq_inv_mul, Nat.cast_sum]

omit [DecidableEq ι] in
private theorem sourceRoots (α : ι → ℂ) (k : ι → ℕ) :
    (Source.sourcePolynomial Finset.univ α k).roots =
      ∑ i, Multiset.replicate (k i) (α i) := by
  classical
  unfold Source.sourcePolynomial
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp only [roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]
  rfl

/-- A scalar multiple has the same derivative roots, including all inherited copies. -/
theorem derivative_roots_split [Nonempty ι]
    (α : ι → ℂ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) (a : ℂ) (ha : a ≠ 0) :
    (C a * Source.sourcePolynomial Finset.univ α m).derivative.roots =
    (Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))).roots +
      ∑ i, Multiset.replicate (m i - 1) (α i) := by
  have hn : Source.mass Finset.univ (fun i => (m i : ℂ)) ≠ 0 := by
    simpa [Source.mass, ← Nat.cast_sum] using
      (Nat.cast_ne_zero.mpr (total_ne_zero m hm) : ((∑ i, m i : ℕ) : ℂ) ≠ 0)
  have hq := (Source.numerator_isMonicOfDegree Finset.univ α _ hn).monic.ne_zero
  have hI : Source.inheritedFactor Finset.univ α m ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  rw [derivative_C_mul, roots_C_mul _ ha,
    Source.inherited_derivative_identity _ _ _ (fun i _ => hm i) hn,
    mul_assoc, roots_C_mul _ hn, roots_mul (mul_ne_zero hq hI),
    normalized_numerator_eq α m hm]
  exact congrArg (_ + ·) (sourceRoots α fun i => m i - 1)

omit [DecidableEq ι] in
private theorem source_eval_ne_zero_iff
    (α : ι → ℂ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    (C a * Source.sourcePolynomial Finset.univ α m).eval z ≠ 0 ↔
      ∀ i, z ≠ α i := by
  simp [Source.sourcePolynomial, eval_prod, ha, Finset.prod_ne_zero_iff,
    (hm _).ne', sub_ne_zero]

/-- Filtering the actual derivative roots by nonvanishing of the polynomial
gives exactly the genuine roots, with their multiplicities. -/
theorem genuine_derivative_roots_eq [Nonempty ι]
    (α : ι → ℂ) (hα : Function.Injective α) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (a : ℂ) (ha : a ≠ 0) :
    let p := C a * Source.sourcePolynomial Finset.univ α m
    p.derivative.roots.filter (fun z => p.eval z ≠ 0) =
    (Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))).roots := by
  classical
  dsimp only
  rw [derivative_roots_split α m hm a ha, Multiset.filter_add]
  have hg : Source.mass Finset.univ (fun i => (rootWeight m i : ℂ)) = 1 := by
    unfold Source.mass
    rw [← Complex.ofReal_sum, sum_rootWeight m hm, Complex.ofReal_one]
  apply Eq.trans (congrArg₂ (· + ·) (Multiset.filter_eq_self.mpr ?_) (Multiset.filter_eq_nil.mpr ?_))
  · simp
  · intro z hz
    rw [source_eval_ne_zero_iff α m hm a ha]
    intro i hzi
    subst z
    exact Source.numerator_ne_zero_at_source _ _ _ hα.injOn (by rw [hg]; exact one_ne_zero)
      (Finset.mem_univ i) (by exact_mod_cast (rootWeight_pos m hm i).ne') (isRoot_of_mem_roots hz)
  · intro z hz haway
    simp [Multiset.mem_sum, Multiset.mem_replicate] at hz
    obtain ⟨i, _, rfl⟩ := hz
    exact (source_eval_ne_zero_iff α m hm a ha _).mp haway i rfl

omit [DecidableEq ι] in
private theorem sum_map_replicates {M : Type*} [AddCommMonoid M]
    (α : ι → ℂ) (k : ι → ℕ) (f : ℂ → M) :
    ((∑ i, Multiset.replicate (k i) (α i)).map f).sum = ∑ i, k i • f (α i) := by
  let L := (Multiset.sumAddMonoidHom (M := M)).comp (Multiset.mapAddMonoidHom f)
  change L (∑ i, Multiset.replicate (k i) (α i)) = _
  rw [map_sum]
  simp [L, Multiset.sumAddMonoidHom, Multiset.map_replicate]

omit [DecidableEq ι] in
theorem source_degree (α : ι → ℂ) (m : ι → ℕ) (a : ℂ) (ha : a ≠ 0) :
    (C a * Source.sourcePolynomial Finset.univ α m).natDegree = ∑ i, m i := by
  rw [natDegree_C_mul ha]
  unfold Source.sourcePolynomial
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow]

omit [DecidableEq ι] in
theorem source_sum_roots {M : Type*} [AddCommMonoid M] (α : ι → ℂ) (m : ι → ℕ)
    (a : ℂ) (ha : a ≠ 0) (f : ℂ → M) :
    ((C a * Source.sourcePolynomial Finset.univ α m).roots.map f).sum =
      ∑ i, m i • f (α i) := by
  rw [roots_C_mul _ ha, sourceRoots]
  exact sum_map_replicates α m f

/-- Arithmetic mean of the polynomial roots, including multiplicity. -/
def rootCentroid (p : ℂ[X]) : ℂ := p.roots.sum / (p.natDegree : ℂ)

/-- Mean squared distance from the centroid, counting all root multiplicities. -/
def rootVariance (p : ℂ[X]) : ℝ :=
  (p.roots.map fun z => Complex.normSq (z - rootCentroid p)).sum / (p.natDegree : ℝ)

omit [DecidableEq ι] in
theorem source_centroid (α : ι → ℂ) (m : ι → ℕ) (a : ℂ) (ha : a ≠ 0) :
    rootCentroid (C a * Source.sourcePolynomial Finset.univ α m) =
      ∑ i, (rootWeight m i : ℂ) * α i := by
  unfold rootCentroid
  rw [source_degree α m a ha]
  have h := source_sum_roots α m a ha (id : ℂ → ℂ)
  rw [Multiset.map_id] at h
  simp only [id_eq, nsmul_eq_mul] at h
  rw [h, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rootWeight, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

omit [DecidableEq ι] in
theorem source_variance (α : ι → ℂ) (m : ι → ℕ) (a : ℂ) (ha : a ≠ 0) :
    let p := C a * Source.sourcePolynomial Finset.univ α m
    rootVariance p = ∑ i, rootWeight m i * Complex.normSq (α i - rootCentroid p) := by
  dsimp only
  unfold rootVariance
  rw [source_degree α m a ha, source_sum_roots α m a ha, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rootWeight, nsmul_eq_mul]
  ring

/-- The Frobenius expression for the distinct-source numerator agrees with
the original variance deficit, in which every root of the derivative is counted. -/
theorem polynomial_deficit_eq [Nonempty ι]
    (α : ι → ℂ) (m : ι → ℕ) (hm : ∀ i, 0 < m i)
    (a : ℂ) (ha : a ≠ 0) (c : ℂ) :
    let p := C a * Source.sourcePolynomial Finset.univ α m
    let f := fun z => Complex.normSq (z - c)
    ((p.natDegree : ℝ) - 2) * (∑ i, rootWeight m i * f (α i)) -
        (p.derivative.roots.map f).sum =
      (∑ i, (1 - 2 * rootWeight m i) * f (α i)) -
        ((Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))).roots.map f).sum := by
  dsimp only
  rw [source_degree α m a ha, derivative_roots_split α m hm a ha, Multiset.map_add,
    Multiset.sum_add, sum_map_replicates]
  simp only [nsmul_eq_mul]
  have hn : ((∑ i, m i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast total_ne_zero m hm
  rw [Finset.mul_sum]
  suffices h : (∑ i, (((↑(∑ j, m j : ℕ) : ℝ) - 2) * (rootWeight m i * Complex.normSq (α i - c)) -
      ((m i - 1 : ℕ) : ℝ) * Complex.normSq (α i - c))) =
        ∑ i, (1 - 2 * rootWeight m i) * Complex.normSq (α i - c) by
    rw [Finset.sum_sub_distrib] at h
    linarith
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_sub (hm i), Nat.cast_one]
  unfold rootWeight
  field_simp [hn]
  ring

end SchoenbergStarter
