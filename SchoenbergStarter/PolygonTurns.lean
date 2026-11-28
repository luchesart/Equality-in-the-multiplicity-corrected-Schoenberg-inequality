import SchoenbergStarter.PolygonEnergy
import Mathlib.Data.List.Rotate

/-! Rotation preserves the area of a closed edge chain. Equality in the global
weighted inequality then forces sharpness at each pair of consecutive edges. -/

noncomputable section
namespace SchoenbergStarter.PolygonEnergy

private theorem triangle_wedge_left (a b c : ℂ) : wedge (a+b) c = wedge a c + wedge b c := by
  simp only [wedge, Complex.add_re, Complex.add_im]
  ring

private theorem triangle_wedge_right (a b c : ℂ) : wedge a (b+c) = wedge a b + wedge a c := by
  simp only [wedge, Complex.add_re, Complex.add_im]
  ring

theorem displacement_append (l s : List Edge) :
    displacement (l ++ s) = displacement l + displacement s := by
  simp [displacement]

theorem area2_append (l s : List Edge) :
    area2 (l ++ s) = area2 l + area2 s + wedge (displacement l) (displacement s) := by
  induction l with
  | nil => simp [area2, displacement, wedge]
  | cons e es ih =>
    simp only [List.cons_append, area2, displacement_append, displacement_cons, ih,
      triangle_wedge_left, triangle_wedge_right]
    ring

theorem displacement_rotate (l : List Edge) (j : ℕ) :
    displacement (l.rotate j) = displacement l := ((l.rotate_perm j).map Prod.snd).sum_eq

theorem energy_rotate (l : List Edge) (j : ℕ) :
    energy (l.rotate j) = energy l :=
  ((l.rotate_perm j).map (fun e : Edge => cotangent e.1 * Complex.normSq e.2)).sum_eq

theorem angle_rotate (l : List Edge) (j : ℕ) :
    angle (l.rotate j) = angle l := ((l.rotate_perm j).map Prod.fst).sum_eq

theorem area2_rotate (l : List Edge) (j : ℕ) (hc : displacement l = 0) :
    area2 (l.rotate j) = area2 l := by
  induction j generalizing l with
  | zero => simp
  | succ j ih =>
    cases l with
    | nil => simp
    | cons e es =>
      have hz : displacement es = -e.2 := by
        rw [displacement_cons, add_comm] at hc
        exact eq_neg_of_add_eq_zero_left hc
      have hend : displacement [e] = e.2 := by simp [displacement]
      have hearea : area2 [e] = 0 := by simp [area2, displacement, wedge]
      rw [List.rotate_cons_succ, ih (es++[e])]
      · rw [area2_append, hearea, hend, area2, hz]
        simp [wedge]
        ring
      · rw [displacement_append,hend,hz, neg_add_cancel]

/-- The exact two-edge inequality produced when two adjacent edges are merged. -/
def TightPair (e f : Edge) : Prop :=
  cotangent (e.1+f.1) * Complex.normSq (e.2+f.2) + 2*wedge e.2 f.2 =
    cotangent e.1 * Complex.normSq e.2 + cotangent f.1 * Complex.normSq f.2

private theorem positive_angle (l : List Edge) (hp : ∀ e ∈ l, 0 < e.1) (hn : l ≠ []) :
    0 < angle l := by
  induction l with
  | nil => contradiction
  | cons e es ih =>
    rw [angle_cons]
    have he := hp e (by simp)
    by_cases ht : es = []
    · simpa [ht, angle] using he
    · have htail := ih (fun f hf => hp f (by simp [hf])) ht
      linarith

private theorem tight_first (e f : Edge) (s : List Edge) (hs : s ≠ [])
    (hp : ∀ v ∈ e::f::s, 0 < v.1) (ha : angle (e::f::s) = Real.pi)
    (hc : displacement (e::f::s) = 0) (he : 2*area2 (e::f::s) = energy (e::f::s)) :
    TightPair e f := by
  let m : Edge := (e.1+f.1,e.2+f.2)
  have hap : 0 < e.1 := hp e (by simp)
  have hbp : 0 < f.1 := hp f (by simp)
  have hsp : ∀ v ∈ s, 0 < v.1 := fun v h => hp v (by simp [h])
  have ht := positive_angle s hsp hs
  simp only [angle_cons] at ha
  have localBound := pair_bound e.1 f.1 e.2 f.2 hap hbp (by linarith)
  have merged := closed_bound (m::s)
    (by intro v h; rcases List.mem_cons.mp h with rfl | h
        · exact add_pos hap hbp
        · exact hsp v h)
    (by simpa only [angle_cons, m, add_assoc] using ha)
    (by simpa only [displacement_cons, m, add_assoc] using hc)
  have ha' : area2 (e::f::s) = area2 (m::s) + wedge e.2 f.2 := by
    simp only [area2, displacement_cons, m, triangle_wedge_left, triangle_wedge_right]
    ring
  rw [ha'] at he
  simp only [energy_cons,m] at he merged
  exact le_antisymm localBound (by linarith)

private theorem tight_head_of_length (l : List Edge) (hL : 3 ≤ l.length)
    (hp : ∀ e ∈ l, 0 < e.1) (ha : angle l = Real.pi) (hc : displacement l = 0)
    (he : 2*area2 l = energy l) : TightPair l[0] l[1] := by
  cases l with
  | nil => simp at hL
  | cons e s =>
    cases s with
    | nil => simp at hL
    | cons f ss =>
      have hss : ss ≠ [] := by intro hs; simp [hs] at hL
      exact tight_first e f ss hss hp ha hc he

/-- Sharpness holds at every adjacent pair indexed inside the edge list. -/
theorem tightPair_at (l : List Edge) (hL : 3 ≤ l.length) (hp : ∀ e ∈ l, 0 < e.1)
    (ha : angle l = Real.pi) (hc : displacement l = 0) (he : 2*area2 l = energy l)
    (j : ℕ) (hj : j+1 < l.length) :
    TightPair l[j] l[j+1] := by
  let r := l.rotate j
  have hr : r.length = l.length := List.length_rotate l j
  have hk0 : 0 < r.length := by omega
  have hk1 : 1 < r.length := by omega
  have h0 : r[0] = l[j] := by
    rw [show r[0] = l[(0+j)%l.length]'(Nat.mod_lt _ (by omega)) from List.getElem_rotate l j 0 hk0]
    simp [Nat.mod_eq_of_lt (by omega : j < l.length)]
  have h1 : r[1] = l[j+1] := by
    rw [show r[1] = l[(1+j)%l.length]'(Nat.mod_lt _ (by omega)) from List.getElem_rotate l j 1 hk1]
    simp [Nat.add_comm 1 j,Nat.mod_eq_of_lt hj]
  rw [← h0, ← h1]
  have hrp : ∀ e ∈ r, 0 < e.1 := fun e h => hp e (List.mem_rotate.mp h)
  have hra : angle r = Real.pi := (angle_rotate l j).trans ha
  have hrc : displacement r = 0 := (displacement_rotate l j).trans hc
  have hre : 2*area2 r = energy r := by rwa [area2_rotate l j hc,energy_rotate l j]
  exact tight_head_of_length r (by omega) hrp hra hrc hre

/-- If the equal-angle weighted bound is attained by this closed polygon, each
successive edge is the preceding edge turned through 2π/K. -/
theorem uniform_rotation_at {K : ℕ} (hK : 3 ≤ K) (v : ℕ → ℂ)
    (hc : displacement ((List.range K).map fun j => (Real.pi/K, v (j+1)-v j)) = 0)
    (he : let l := (List.range K).map fun j => (Real.pi/K, v (j+1)-v j)
          2*area2 l = energy l)
    (j : ℕ) (hj : j+2 ≤ K) :
    v (j+2)-v (j+1) = Complex.exp (((2*(Real.pi/K):ℝ):ℂ)*Complex.I)*(v (j+1)-v j) := by
  let a := Real.pi/(K:ℝ)
  let l : List Edge := (List.range K).map fun t => (a,v (t+1)-v t)
  have hkR : (2:ℝ) < K := by exact_mod_cast (show 2 < K by omega)
  have ha : 0 < a := div_pos Real.pi_pos (by linarith)
  have h2 : a+a < Real.pi := by
    change Real.pi/K + Real.pi/K < Real.pi
    rw [← add_div, div_lt_iff₀ (by linarith : (0:ℝ)<K)]
    nlinarith [Real.pi_pos]
  have hl : l.length = K := by simp [l]
  have hpos : ∀ e ∈ l, 0 < e.1 := by
    intro e h
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
    exact ha
  have hang : angle l = Real.pi := by
    simp [l, angle, Function.comp_def, a, nsmul_eq_mul]
    field_simp
  have ht := tightPair_at l (by omega) hpos hang hc he j (by omega)
  apply equal_turn a _ _ ha h2
  simpa [TightPair, l] using ht

end SchoenbergStarter.PolygonEnergy
