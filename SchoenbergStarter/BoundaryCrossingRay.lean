import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Tactic

/-! A nonconstant holomorphic disk map taking the centre to zero meets
every ray in a nonzero boundary value. -/

open Set Metric

namespace SchoenbergStarter.Crossing

private theorem advance_in_open {s : Set ℂ} (hs : IsOpen s)
    (v : ℂ) (t : ℝ) (ht : (t : ℂ)*v ∈ s) :
    ∃ t' : ℝ, t < t' ∧ (t' : ℂ)*v ∈ s := by
  have hc : Continuous (fun u : ℝ => (u : ℂ)*v) := by fun_prop
  have hp := hs.preimage hc
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hp t ht
  refine ⟨t+ε/2, by linarith, hb ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity : 0 < ε/2)]
  linarith

/-- There is a boundary input on each prescribed nonzero ray of unit direction. -/
theorem disk_boundary_ray (g : ℂ → ℂ)
    (hc : ContinuousOn g (closedBall 0 1)) (hd : DifferentiableOn ℂ g (ball 0 1))
    (hzero : g 0 = 0) (hn : ∃ z ∈ ball (0:ℂ) 1, g z ≠ 0)
    (v : ℂ) (hv : ‖v‖ = 1) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ g z = (t : ℂ)*v := by
  have h0 : (0 : ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self zero_lt_one
  let U := g '' ball (0:ℂ) 1
  let K := g '' closedBall (0:ℂ) 1
  have hUK : U ⊆ K := image_mono ball_subset_closedBall
  have hKU : IsCompact K := (isCompact_closedBall (0:ℂ) 1).image_of_continuousOn hc
  have hU : IsOpen U := by
    have h := (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0:ℂ) (1:ℝ)).isPreconnected
    rcases h with ⟨a, ha⟩ | hop
    · obtain ⟨z, hz, hgz⟩ := hn
      exact (hgz ((ha z hz).trans ((ha 0 h0).symm.trans hzero))).elim
    · exact hop _ (Subset.rfl) isOpen_ball
  have hzeroU : (0:ℂ) ∈ U := ⟨0,h0,hzero⟩
  obtain ⟨r, hr, hrU⟩ := advance_in_open hU v 0 (by simpa using hzeroU)
  obtain ⟨y, _, hmax⟩ := hKU.exists_isMaxOn ⟨0, hUK hzeroU⟩
    (continuous_norm.continuousOn : ContinuousOn (norm : ℂ → ℝ) K)
  let along : ℝ → ℂ := fun t => (t : ℂ)*v
  have ha : Continuous along := by dsimp [along]; fun_prop
  let T := Icc (0:ℝ) ‖y‖ ∩ along ⁻¹' K
  have hT : IsCompact T := isCompact_Icc.inter_right (hKU.isClosed.preimage ha)
  have htmem (s : ℝ) (hs : 0 ≤ s) (hsK : along s ∈ K) : s ∈ T := by
    have bound := (isMaxOn_iff.mp hmax) _ hsK
    change ‖(s : ℂ)*v‖ ≤ ‖y‖ at bound
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs, hv, mul_one] at bound
    exact ⟨⟨hs,bound⟩,hsK⟩
  have hrT := htmem r hr.le (hUK hrU)
  obtain ⟨t, ht, htmax⟩ := hT.exists_isMaxOn ⟨r,hrT⟩ continuous_id.continuousOn
  have htpos : 0 < t := hr.trans_le ((isMaxOn_iff.mp htmax) _ hrT)
  obtain ⟨z, hz, hgz⟩ := ht.2
  refine ⟨z, ?_, t, htpos, hgz⟩
  have hzle : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  refine hzle.antisymm (not_lt.mp ?_)
  intro hlt
  have hzinner : z ∈ ball (0:ℂ) 1 := by simpa [Metric.mem_ball] using hlt
  obtain ⟨s, hts, hs⟩ := advance_in_open hU v t ⟨z, hzinner, hgz⟩
  exact hts.not_ge ((isMaxOn_iff.mp htmax) _ (htmem s (htpos.trans hts).le (hUK hs)))

end SchoenbergStarter.Crossing
