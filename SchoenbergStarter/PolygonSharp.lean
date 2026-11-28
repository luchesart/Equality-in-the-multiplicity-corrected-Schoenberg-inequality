import SchoenbergStarter.PolygonInequality
import SchoenbergStarter.PolygonTurns
import SchoenbergStarter.PolygonBoundary

/-! The complete equality test for closed polygonal chains. It permits
nonconvex chains, repeated nonadjacent vertices, and arbitrary labels after
the closing vertex. The positive orientation is recorded by the signed area. -/

noncomputable section

namespace SchoenbergStarter.PolygonMetric

/-- Sharp polygonal isoperimetry, with rigidity proved for the input
coordinates. Every directed side must have positive length. -/
theorem closed_iso_equality_iff_regularVertex {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hc : v K = v 0) (hside : ∀ j < K, 0 < ‖v (j+1)-v j‖) :
    orderedPerimeter K v ^ 2 = 4*K*Real.tan (Real.pi/K)*signedArea K v ↔
      ∃ w a : ℂ, a ≠ 0 ∧ ∀ j : ℕ, j ≤ K → v j = regularVertex K w a j := by
  constructor
  · intro he
    obtain ⟨_, henergy⟩ := PolygonInequality.closed_iso_tight hK v hc hside he
    have hdisp := PolygonInequality.edgeList_displacement K v (fun _ => Real.pi/K)
    rw [hc, sub_self] at hdisp
    apply regularVertex_of_edge_turns hK v
    · have hpos := hside 0 (by omega)
      simpa using (sub_ne_zero.mp (norm_pos_iff.mp hpos))
    · intro j hj
      exact PolygonEnergy.uniform_rotation_at hK v hdisp henergy j hj
  · rintro ⟨w,a,_,hv⟩
    exact metric_equality_of_regularVertex hK v w a hv

/-- In the sharp case all input vertices lie on a common nonzero K-th
power locus. Every one of the K vertices is distinct. -/
theorem closed_iso_sharp_support {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hc : v K = v 0) (hside : ∀ j < K, 0 < ‖v (j+1)-v j‖)
    (he : orderedPerimeter K v ^ 2 = 4*K*Real.tan (Real.pi/K)*signedArea K v) :
    (boundaryVertices K v).card = K ∧
      ∃ w B : ℂ, B ≠ 0 ∧ ∀ z ∈ boundaryVertices K v, (z-w)^K = B := by
  obtain ⟨w,a,ha,hv⟩ := (closed_iso_equality_iff_regularVertex hK v hc hside).1 he
  have hs : boundaryVertices K v = boundaryVertices K (regularVertex K w a) := by
    apply Finset.image_congr
    intro j hj
    exact hv j (Finset.mem_range.mp hj).le
  rw [hs]
  refine ⟨card_regular_boundary (by omega) w a ha, w, a^K, pow_ne_zero _ ha, ?_⟩
  intro z hz
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  exact regularVertex_common_power (by omega) w a j

end SchoenbergStarter.PolygonMetric
