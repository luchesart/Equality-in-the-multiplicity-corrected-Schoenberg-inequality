import SchoenbergStarter.PolygonBoundary

/-! A left-supporting directed traversal of the vertices of a regular polygon takes
the positively ordered neighbour at every step. This permits the metric conclusion
for the given hull boundary, regardless of the starting vertex. -/

noncomputable section

open scoped BigOperators
namespace SchoenbergStarter.PolygonMetric

private theorem cross_common_factor (a x y : ℂ) :
    cross (a*x) (a*y) = Complex.normSq a * cross x y := by
  simp only [cross,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

private theorem cross_unit_chords (x y : ℝ) :
    cross (Complex.exp ((2*x : ℝ) * Complex.I)-1)
      (Complex.exp ((2*y : ℝ) * Complex.I)-1) =
      4 * Real.sin x * Real.sin y * Real.sin (y-x) := by
  have hc (t : ℝ) : Real.cos (2*t)-1 = -2 * Real.sin t ^ 2 := by
    nlinarith [Real.cos_two_mul t,Real.sin_sq_add_cos_sq t]
  simp only [cross,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    sub_zero,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re,hc,
    Real.sin_two_mul,Real.sin_sub]
  ring

private theorem step_pow_exp (K j : ℕ) : step K ^ j =
    Complex.exp ((2*((j:ℝ)*(Real.pi/K)) : ℝ) * Complex.I) := by
  unfold step
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Skipping the positive neighbour puts that neighbour strictly to the
right of the chord, as seen from the initial root of unity. -/
theorem skipped_neighbour_right {K j : ℕ} (hK : 3 ≤ K) (hj : 1 < j) (hjK : j < K) :
    cross (step K ^ j - 1) (step K - 1) < 0 := by
  let t := Real.pi / K
  have hk : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have ht : 0 < t := div_pos Real.pi_pos hk
  have hj' : (1:ℝ) < j := by exact_mod_cast hj
  have hjK' : (j:ℝ) < K := by exact_mod_cast hjK
  have hid : (K : ℝ) * t = Real.pi := by dsimp [t]; field_simp
  have hb : (j:ℝ)*t < Real.pi := by nlinarith [mul_lt_mul_of_pos_right hjK' ht]
  have hgt : t < (j:ℝ)*t := by nlinarith [mul_lt_mul_of_pos_right hj' ht]
  rw [step_pow_exp]
  change cross (Complex.exp ((2 * ((j:ℝ)*t) : ℝ) * Complex.I)-1)
    (Complex.exp ((2*t : ℝ) * Complex.I)-1) < 0
  rw [cross_unit_chords]
  have hs := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (j:ℝ)*t) hb
  have hs' := Real.sin_pos_of_pos_of_lt_pi ht (by linarith)
  have hd := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith : (j:ℝ)*t-t<Real.pi)
  have hd' : Real.sin (t - (j:ℝ)*t) < 0 := by rw [← neg_sub,Real.sin_neg]; linarith
  exact mul_neg_of_pos_of_neg (by positivity) hd'

private theorem step_of_supporting_chord {K : ℕ} (hK : 3 ≤ K) {w a x y : ℂ}
    (ha : a ≠ 0) (hx : x ∈ boundaryVertices K (regularVertex K w a))
    (hy : y ∈ boundaryVertices K (regularVertex K w a)) (hne : y ≠ x)
    (hleft : ∀ z ∈ boundaryVertices K (regularVertex K w a), 0 ≤ cross (y-x) (z-x)) :
    y-w = (x-w) * step K := by
  have hK0 : K ≠ 0 := by omega
  letI : NeZero K := ⟨hK0⟩
  have hpow {z : ℂ} (hz : z ∈ boundaryVertices K (regularVertex K w a)) :
      (z-w)^K = a^K := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact regularVertex_common_power hK0 w a j
  have hx0 : x-w ≠ 0 := by
    intro h
    exact pow_ne_zero K ha (by simpa [h,zero_pow hK0] using (hpow hx).symm)
  have hr : ((y-w)/(x-w)) ^ K = 1 := by
    rw [div_pow,hpow hx,hpow hy,div_self (pow_ne_zero _ ha)]
  obtain ⟨j,hj,hrj⟩ := (step_primitive hK0).eq_pow_of_pow_eq_one hr
  have hy' : y-w = (x-w)*step K^j := by rw [hrj]; field_simp
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at hy'
    exact hne hy'
  have hnext : w+(x-w)*step K ∈ boundaryVertices K (regularVertex K w a) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    apply Finset.mem_image.mpr
    refine ⟨(i+1)%K,Finset.mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hK0)), ?_⟩
    have hmod : step K ^ ((i+1)%K) = step K ^ (i+1) := by
      conv_lhs => arg 2; rw [(step_primitive hK0).eq_orderOf]
      exact pow_mod_orderOf _ _
    simp only [regularVertex,hmod,pow_succ]
    ring
  have h1 : j = 1 := by
    by_contra h
    have hsign := skipped_neighbour_right hK (by omega : 1<j) hj
    have hbad := hleft _ hnext
    rw [show y-x=(x-w)*(step K^j-1) by linear_combination hy',
      show w+(x-w)*step K-x=(x-w)*(step K-1) by ring, cross_common_factor] at hbad
    exact (not_lt_of_ge hbad) (mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hx0) hsign)
  simpa only [h1,pow_one] using hy'

/-- Metric equality for the given positively oriented boundary of regular
support. The order is inferred from its actual supporting half-planes. -/
theorem regular_hull_order_equality {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hc : v K = v 0) (hedge : ∀ j < K, v (j+1) ≠ v j)
    (left : ∀ j < K, ∀ x ∈ boundaryVertices K v, 0 ≤ cross (v (j+1)-v j) (x-v j))
    (hreg : ∃ w a : ℂ, a ≠ 0 ∧ boundaryVertices K v = boundaryVertices K (regularVertex K w a)) :
    orderedPerimeter K v ^ 2 = 4*K*Real.tan (Real.pi/K)*signedArea K v := by
  obtain ⟨w,a,ha,he⟩ := hreg
  have hm (j : ℕ) (hj : j < K) : v j ∈ boundaryVertices K v :=
    Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  have hnext (j : ℕ) (hj : j < K) : v (j+1)-w = (v j-w)*step K := by
    have hy : v (j+1) ∈ boundaryVertices K v := by
      rcases (Nat.succ_le_of_lt hj).eq_or_lt with h|h
      · rw [show j+1=K by omega,hc]; exact hm 0 (by omega)
      · exact hm _ h
    exact step_of_supporting_chord hK ha (he ▸ hm j hj) (he ▸ hy) (hedge j hj)
      (fun z hz => left j hj z (he.symm ▸ hz))
  apply metric_equality_of_regularVertex hK v w (v 0-w)
  intro j hj
  induction j with
  | zero => simp [regularVertex]
  | succ j ih =>
    have h := hnext j (by omega)
    rw [ih (by omega)] at h
    simp only [regularVertex,pow_succ] at *
    linear_combination h

/-- All regular vertices lie in the closed left half-plane of every
positively directed edge of the canonical regular polygon. -/
theorem regular_support_left {K : ℕ} (hK : 3 ≤ K) (w a : ℂ)
    (j : ℕ) (_hj : j < K) (x : ℂ) (hx : x ∈ boundaryVertices K (regularVertex K w a)) :
    0 ≤ cross (regularVertex K w a (j+1)-regularVertex K w a j)
      (x-regularVertex K w a j) := by
  by_cases ha : a=0
  · simp [regularVertex,ha,cross]
  have hK0 : K ≠ 0 := by omega
  letI : NeZero K := ⟨hK0⟩
  let u := regularVertex K w a j-w
  have hup : u^K=a^K := regularVertex_common_power hK0 w a j
  have hu : u ≠ 0 := fun hu => pow_ne_zero K ha (by simpa [hu,zero_pow hK0] using hup.symm)
  have hxpow : (x-w)^K = a^K := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact regularVertex_common_power hK0 w a i
  have hr : ((x-w)/u)^K=1 := by rw [div_pow,hxpow,hup,div_self (pow_ne_zero _ ha)]
  obtain ⟨m,hm,hrm⟩ := (step_primitive hK0).eq_pow_of_pow_eq_one hr
  have hws : x-w=u*step K^m := by rw [hrm]; field_simp
  have hv : regularVertex K w a j=w+u := by dsimp [u]; ring
  have hnext : regularVertex K w a (j+1)-regularVertex K w a j = u*(step K-1) := by
    simp only [u,regularVertex,pow_succ]
    ring
  rw [hnext,hv,show x-(w+u) = u*(step K^m-1) by linear_combination hws,cross_common_factor]
  apply mul_nonneg (Complex.normSq_nonneg _)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp [cross]
  rcases (Nat.succ_le_of_lt hm0).eq_or_lt with h|h
  · have hm1 : m=1 := by omega
    simp only [hm1,pow_one,cross]
    ring_nf
    exact le_rfl
  have hbad := skipped_neighbour_right hK (by omega : 1<m) hm
  unfold cross at hbad ⊢
  linarith

end SchoenbergStarter.PolygonMetric
