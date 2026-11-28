import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! A weighted shoelace inequality for oriented plane polygons. -/
noncomputable section
namespace SchoenbergStarter.PolygonEnergy
open Real Complex

abbrev Edge := ℝ × ℂ
def wedge (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re
def cotangent (x : ℝ) : ℝ := Real.cos x / Real.sin x
def angle (l : List Edge) : ℝ := (l.map Prod.fst).sum
def displacement (l : List Edge) : ℂ := (l.map Prod.snd).sum
def energy (l : List Edge) : ℝ := (l.map (fun e => cotangent e.1 * Complex.normSq e.2)).sum
/-- Twice the signed area of the path closed by its endpoint chord. -/
def area2 : List Edge → ℝ
  | [] => 0
  | e :: es => wedge e.2 (displacement es) + area2 es

@[simp] theorem angle_cons (e : Edge) (l : List Edge) : angle (e::l) = e.1 + angle l := by simp [angle]
@[simp] theorem displacement_cons (e : Edge) (l : List Edge) :
    displacement (e::l) = e.2 + displacement l := by simp [displacement]
@[simp] theorem energy_cons (e : Edge) (l : List Edge) :
    energy (e::l) = cotangent e.1 * Complex.normSq e.2 + energy l := by simp [energy]


private theorem cot_diff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a+b < Real.pi) :
    (cotangent a - cotangent (a+b)) * (Real.sin a * Real.sin (a+b)) = Real.sin b := by
  have hsa := Real.sin_pos_of_pos_of_lt_pi ha (show a < Real.pi by linarith)
  have hss := Real.sin_pos_of_pos_of_lt_pi (show 0 < a+b by linarith) h
  unfold cotangent
  field_simp [hsa.ne', hss.ne']
  have hd := Real.sin_sub (a+b) a
  rw [show a+b-a=b by ring] at hd
  linarith

private theorem pair_identity (a b : ℝ) (u v : ℂ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b < Real.pi) :
    (cotangent a * Complex.normSq u + cotangent b * Complex.normSq v -
      (cotangent (a+b) * Complex.normSq (u+v) + 2 * wedge u v)) *
      (Real.sin a * Real.sin b * Real.sin (a+b)) =
    Complex.normSq ((Real.sin a : ℂ) * v - (Real.sin b : ℂ) *
      (Complex.exp (((a+b : ℝ) : ℂ) * Complex.I) * u)) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < a+b by linarith) hab
  have h1 := cot_diff a b ha hb hab
  have h2 := cot_diff b a hb ha (by linarith)
  rw [add_comm b a] at h2
  let M := Real.sin a * Real.sin b * Real.sin (a+b)
  have hA : (cotangent a-cotangent (a+b))*M = Real.sin b^2 := by
    dsimp [M]; linear_combination Real.sin b * h1
  have hB : (cotangent b-cotangent (a+b))*M = Real.sin a^2 := by
    dsimp [M]; linear_combination Real.sin a * h2
  have hC : cotangent (a+b)*M = Real.cos (a+b)*Real.sin a*Real.sin b := by
    dsimp [M, cotangent]; field_simp
  change _ * M = _
  calc
    _ = ((cotangent a-cotangent (a+b))*M)*Complex.normSq u +
        ((cotangent b-cotangent (a+b))*M)*Complex.normSq v -
        2*(cotangent (a+b)*M)*(u.re*v.re+u.im*v.im) - 2*M*wedge u v := by
          simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im]
          ring
    _ = _ := by
      rw [hA,hB,hC,Complex.exp_mul_I]
      simp only [Complex.normSq_apply, wedge, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, zero_mul, mul_zero, add_zero, zero_add,
        sub_zero, mul_one, M]
      linear_combination -(Real.sin b^2 * (u.re^2 + u.im^2)) * Real.sin_sq_add_cos_sq (a+b)

theorem pair_bound (a b : ℝ) (u v : ℂ) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b < Real.pi) :
    cotangent (a+b)*Complex.normSq (u+v) + 2*wedge u v ≤
    cotangent a*Complex.normSq u + cotangent b*Complex.normSq v := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi ha (show a < π by linarith)
  have h2 := Real.sin_pos_of_pos_of_lt_pi hb (show b < π by linarith)
  have hs := Real.sin_pos_of_pos_of_lt_pi (show 0 < a+b by linarith) hab
  have hr := pair_identity a b u v ha hb hab
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_right (mul_pos (mul_pos h1 h2) hs)).mp
    (hr.symm ▸ Complex.normSq_nonneg _))

theorem equal_turn (a : ℝ) (u v : ℂ) (ha : 0<a) (h2 : a+a < Real.pi)
    (he : cotangent (a+a)*Complex.normSq (u+v)+2*wedge u v =
      cotangent a*Complex.normSq u+cotangent a*Complex.normSq v) :
    v = Complex.exp (((2*a : ℝ):ℂ)*Complex.I)*u := by
  have id := pair_identity a a u v ha ha h2
  rw [he, sub_self, zero_mul] at id
  have hz := sub_eq_zero.mp (Complex.normSq_eq_zero.mp id.symm)
  have hsin : (Real.sin a : ℂ) ≠ 0 := by exact_mod_cast
    (Real.sin_pos_of_pos_of_lt_pi ha (show a < π by linarith)).ne'
  simpa [two_mul] using mul_left_cancel₀ hsin hz

private theorem angle_nonneg (l : List Edge) (hp : ∀ e ∈ l, 0 < e.1) : 0 ≤ angle l := by
  induction l with
  | nil => simp [angle]
  | cons e l ih => rw [angle_cons]; exact add_nonneg (hp e (by simp)).le (ih (fun x hx => hp _ (by simp [hx])))

private theorem angle_positive {l : List Edge} (hne : l ≠ []) (hp : ∀ e ∈ l, 0 < e.1) :
    0 < angle l := by
  cases l with
  | nil => contradiction
  | cons e l => rw [angle_cons]; exact add_pos_of_pos_of_nonneg (hp e (by simp)) (angle_nonneg l (fun x hx => hp _ (by simp [hx])))

/-- An open chain is bounded below by the energy of its single chord. -/
theorem chord_bound (l : List Edge) (hp : ∀ e ∈ l, 0 < e.1) (ha : angle l < Real.pi) :
    cotangent (angle l)*Complex.normSq (displacement l) + 2*area2 l ≤ energy l := by
  induction l with
  | nil => simp [angle,displacement,area2,energy]
  | cons e l ih =>
    by_cases hn : l = []
    · subst l; simp [angle,displacement,area2,energy,wedge]
    · have he := hp e (by simp)
      have ht : ∀ x ∈ l, 0 < x.1 := fun x hx => hp _ (by simp [hx])
      rw [angle_cons] at ha
      have h := pair_bound e.1 (angle l) e.2 (displacement l) he (angle_positive hn ht) ha
      have hr := ih ht (by linarith)
      rw [angle_cons, displacement_cons,energy_cons,area2]
      linarith

theorem closed_bound (l : List Edge) (hp : ∀ e ∈ l, 0 < e.1) (ha : angle l = Real.pi)
    (hc : displacement l = 0) : 2 * area2 l ≤ energy l := by
  cases l with
  | nil => simp [angle] at ha; linarith [Real.pi_pos]
  | cons e l =>
    rw [angle_cons] at ha
    rw [displacement_cons] at hc
    have he := hp e (by simp)
    have hr := chord_bound l (fun x hx => hp _ (by simp [hx])) (by linarith)
    have hd : displacement l = -e.2 := eq_neg_of_add_eq_zero_right hc
    have hcot : cotangent (angle l) = -cotangent e.1 := by
      rw [show angle l = π - e.1 by linarith]
      simp [cotangent, neg_div]
    rw [hcot,hd, Complex.normSq_neg] at hr
    rw [area2,energy_cons,hd]
    have hw : wedge e.2 (-e.2) = 0 := by simp [wedge]; ring
    rw [hw,zero_add]
    linarith

end SchoenbergStarter.PolygonEnergy
