import SchoenbergStarter.PolygonAngles
import SchoenbergStarter.PolygonEnergy
import SchoenbergStarter.PolygonMetric

/-! The polygonal isoperimetric inequality for a closed ordered boundary. The signed
shoelace area and the perimeter are computed from the actual vertex sequence. -/
noncomputable section
open scoped BigOperators
namespace SchoenbergStarter.PolygonInequality
open PolygonMetric PolygonEnergy

/-- The ordered edge chain with a prescribed angle label for each edge. -/
def edgeList (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) : List Edge :=
  (List.range K).map fun j => (θ j, v (j+1) - v j)

private theorem range_list_sum {A : Type*} [AddCommMonoid A] (K : ℕ) (f : ℕ → A) :
    ((List.range K).map f).sum = ∑ j ∈ Finset.range K, f j := by
  induction K with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem edgeList_angle (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) :
    angle (edgeList K v θ) = ∑ j ∈ Finset.range K, θ j := by
  simpa only [angle, edgeList, List.map_map, Function.comp_def] using range_list_sum K θ

theorem edgeList_displacement (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) :
    displacement (edgeList K v θ) = v K - v 0 := by
  unfold displacement edgeList
  simp only [List.map_map, Function.comp_def, range_list_sum, Finset.sum_range_sub]

theorem edgeList_energy (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) :
    energy (edgeList K v θ) =
      ∑ j ∈ Finset.range K, cotangent (θ j) * Complex.normSq (v (j+1)-v j) := by
  unfold energy edgeList
  simp only [List.map_map, Function.comp_def, range_list_sum]

private theorem area2_snoc (es : List Edge) (f : Edge) :
    area2 (es ++ [f]) = area2 es + wedge (displacement es) f.2 := by
  induction es with
  | nil => simp [area2, displacement, wedge]
  | cons e l ih =>
    simp only [List.cons_append, area2, ih, displacement_cons]
    have d : displacement (l ++ [f]) = displacement l + f.2 := by simp [displacement]
    rw [d]
    simp only [wedge, Complex.add_re, Complex.add_im]
    ring

private theorem edgeList_shoelace (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) :
    area2 (edgeList K v θ) =
      (∑ j ∈ Finset.range K, cross (v j) (v (j+1))) - cross (v 0) (v K) := by
  induction K with
  | zero => simp [edgeList, area2, cross]
            ring
  | succ n ih =>
    change area2 ((List.range (n+1)).map _) = _
    rw [List.range_succ, List.map_append, List.map_singleton, area2_snoc]
    change area2 (edgeList n v θ) + wedge (displacement (edgeList n v θ)) (v (n+1) - v n) = _
    rw [ih, edgeList_displacement, Finset.sum_range_succ]
    simp only [wedge, cross, Complex.sub_re, Complex.sub_im]
    ring

theorem edgeList_area2 (K : ℕ) (v : ℕ → ℂ) (θ : ℕ → ℝ) (hc : v K = v 0) :
    area2 (edgeList K v θ) = 2 * signedArea K v := by
  rw [edgeList_shoelace, hc, signedArea]
  simp only [cross]
  ring

private theorem scaled_edge_energy {s : ℝ} (hs : 0 < s) {d : ℂ} (hd : 0 < ‖d‖) :
    cotangent (Real.arctan (s * ‖d‖)) * Complex.normSq d = ‖d‖ / s := by
  have reciprocal (x : ℝ) : cotangent x = (Real.tan x)⁻¹ := by
    rw [cotangent, Real.tan_eq_sin_div_cos, inv_div]
  rw [reciprocal, Real.tan_arctan, ← Complex.sq_norm]
  field_simp [hs.ne',hd.ne']

private theorem scaled_bound {K : ℕ} (v : ℕ → ℂ) (hc : v K = v 0)
    (hl : ∀ i < K, 0 < ‖v (i+1)-v i‖) (s : ℝ) (hs : 0 < s)
    (hsum : (∑ i : Fin K, Real.arctan (s * ‖v (i.val+1)-v i.val‖)) = Real.pi)
    :
    let θ : ℕ → ℝ := fun i => Real.arctan (s * ‖v (i+1)-v i‖)
    energy (edgeList K v θ) = orderedPerimeter K v / s ∧
      4 * signedArea K v ≤ orderedPerimeter K v / s := by
  dsimp only
  let θ : ℕ → ℝ := fun i => Real.arctan (s * ‖v (i+1)-v i‖)
  have ha : angle (edgeList K v θ) = Real.pi := by
    rw [edgeList_angle, ← Fin.sum_univ_eq_sum_range θ K]
    exact hsum
  have hpos : ∀ e ∈ edgeList K v θ, 0 < e.1 := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    exact Real.arctan_pos.mpr (mul_pos hs (hl _ (List.mem_range.mp hi)))
  have hzero : displacement (edgeList K v θ) = 0 := by rw [edgeList_displacement, hc, sub_self]
  have h : energy (edgeList K v θ) = orderedPerimeter K v / s := by
    rw [edgeList_energy, orderedPerimeter, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    exact scaled_edge_energy hs (hl _ (Finset.mem_range.mp hj))
  refine ⟨h, ?_⟩
  have H := closed_bound _ hpos ha hzero
  rw [edgeList_area2 _ _ _ hc, h] at H
  linarith

private theorem polygon_sharp_data {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ) (hc : v K = v 0)
    (hside : ∀ i < K, 0 < ‖v (i+1)-v i‖) :
    4 * K * Real.tan (Real.pi / K) * signedArea K v ≤ orderedPerimeter K v ^ 2 ∧
    (orderedPerimeter K v ^ 2 = 4 * K * Real.tan (Real.pi/K) * signedArea K v →
    (∀ i < K, ∀ j < K, ‖v (i+1)-v i‖ = ‖v (j+1)-v j‖) ∧
    2 * area2 (edgeList K v (fun _ => Real.pi/K)) = energy (edgeList K v (fun _ => Real.pi/K))) := by
  let l : Fin K → ℝ := fun i => ‖v (i.val+1) - v i.val‖
  let P := orderedPerimeter K v
  let C := (K : ℝ) * Real.tan (Real.pi/K)
  have hKR : (2:ℝ) < K := by exact_mod_cast (show 2 < K by omega)
  have hKpos : (0:ℝ) < K := by linarith
  have hC : 0 < C := mul_pos hKpos (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
    ((div_lt_iff₀ hKpos).mpr (by nlinarith [Real.pi_pos])))
  have hP : 0 < P := Finset.sum_pos (fun i hi => hside _ (Finset.mem_range.mp hi))
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hlen (i : Fin K) : 0 < l i := hside _ i.isLt
  obtain ⟨s,hs,hsum⟩ := PolygonAngles.exists_angle_scale hK l hlen
  obtain ⟨hp,hrig⟩ := PolygonAngles.angle_scale_perimeter hK l hlen s hs hsum
  have hper : ∑ i, l i = P := Fin.sum_univ_eq_sum_range (fun j => ‖v (j+1)-v j‖) K
  rw [hper] at hp hrig
  change C ≤ s*P at hp
  let θ := fun i : ℕ => Real.arctan (s * ‖v (i+1)-v i‖)
  obtain ⟨henergy,ha⟩ := scaled_bound v hc hside s hs hsum
  change 4 * signedArea K v ≤ P / s at ha
  change energy (edgeList K v θ) = P / s at henergy
  have hfirst := mul_le_mul_of_nonneg_left ha hC.le
  have hsecond : C * (P/s) ≤ P^2 := by
    rw [← mul_div_assoc, div_le_iff₀ hs]
    nlinarith only [mul_le_mul_of_nonneg_right hp hP.le]
  rw [show 4 * K * Real.tan (Real.pi / K) * signedArea K v = C * (4 * signedArea K v) by
    dsimp [C]; ring]
  refine ⟨hfirst.trans hsecond, ?_⟩
  intro eq
  change P^2 = C * (4 * signedArea K v) at eq
  have hmid : C * (P/s) = P^2 := le_antisymm hsecond (eq.le.trans hfirst)
  have harea : 4 * signedArea K v = P / s := mul_left_cancel₀ hC.ne' (eq.symm.trans hmid.symm)
  have hCp : C = s*P := by
    rw [← mul_div_assoc] at hmid
    have h := (div_eq_iff hs.ne').mp hmid
    apply mul_right_cancel₀ hP.ne'
    nlinarith only [h]
  have hequal := hrig hCp
  refine ⟨fun i hi j hj => hequal ⟨i,hi⟩ ⟨j,hj⟩, ?_⟩
  let i₀ : Fin K := ⟨0, by omega⟩
  have hθeq (i : Fin K) : θ i = θ i₀ := by
    change Real.arctan (s*l i) = Real.arctan (s*l i₀)
    rw [hequal i i₀]
  have hθsum : (K:ℝ) * θ i₀ = Real.pi := calc
    _ = ∑ _ : Fin K, θ i₀ := by simp
    _ = ∑ i : Fin K, θ i := Finset.sum_congr rfl (fun i _ => (hθeq i).symm)
    _ = Real.pi := hsum
  have hsingle : θ i₀ = Real.pi / K :=
    (eq_div_iff hKpos.ne').mpr (by simpa only [mul_comm] using hθsum)
  have hel : edgeList K v θ = edgeList K v (fun _ => Real.pi/K) := by
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    change (θ i, _) = ((Real.pi / K), _)
    rw [(hθeq ⟨i,hi'⟩).trans hsingle]
  rw [← hel, edgeList_area2 _ _ _ hc, henergy]
  linarith

/-- The polygonal isoperimetric inequality for every closed boundary with positive edge lengths. -/
theorem closed_iso_bound {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ) (hc : v K = v 0)
    (hside : ∀ i < K, 0 < ‖v (i+1)-v i‖) :
    4 * K * Real.tan (Real.pi / K) * signedArea K v ≤ orderedPerimeter K v ^ 2 :=
  (polygon_sharp_data hK v hc hside).1

/-- Sharpness forces equal side lengths and equality in the constant-angle edge inequality. -/
theorem closed_iso_tight {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ) (hc : v K = v 0)
    (hside : ∀ i < K, 0 < ‖v (i+1)-v i‖)
    (heq : orderedPerimeter K v ^ 2 = 4 * K * Real.tan (Real.pi / K) * signedArea K v) :
    (∀ i < K, ∀ j < K, ‖v (i+1)-v i‖ = ‖v (j+1)-v j‖) ∧
    2 * area2 (edgeList K v (fun _ => Real.pi/K)) = energy (edgeList K v (fun _ => Real.pi/K)) :=
  (polygon_sharp_data hK v hc hside).2 heq

end SchoenbergStarter.PolygonInequality
