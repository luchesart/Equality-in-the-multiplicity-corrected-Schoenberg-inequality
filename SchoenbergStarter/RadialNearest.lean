import SchoenbergStarter.Nearest
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Quantitative strengthening of the finite nearest-distance principle. -/
noncomputable section
open scoped BigOperators

namespace SchoenbergStarter

variable {I J : Type*} [Fintype I] [Nonempty I]

/-- Smallest value on the nonempty finite source set. -/
def radialMin (s : I → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty s

/-- Largest value on the nonempty finite source set. -/
def radialMax (s : I → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty s

theorem radialMin_le (s : I → ℝ) (i : I) : radialMin s ≤ s i :=
  Finset.inf'_le s (Finset.mem_univ i)

theorem le_radialMax (s : I → ℝ) (i : I) : s i ≤ radialMax s :=
  Finset.le_sup' s (Finset.mem_univ i)

theorem radialMin_attained (s : I → ℝ) : ∃ a, radialMin s = s a := by
  obtain ⟨a, _, h⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty s
  exact ⟨a, h⟩

theorem radialMax_attained (s : I → ℝ) : ∃ a, radialMax s = s a := by
  obtain ⟨a, _, h⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty s
  exact ⟨a, h⟩

theorem radialMin_pos {s : I → ℝ} (h : ∀ i, 0 < s i) : 0 < radialMin s := by
  obtain ⟨a, ha⟩ := radialMin_attained s
  rw [ha]
  exact h a

theorem radialMin_le_radialMax (s : I → ℝ) : radialMin s ≤ radialMax s := by
  obtain ⟨a, ha⟩ := radialMin_attained s
  rw [ha]
  exact le_radialMax s a

/-- The geometric factor expressed in squared radii s. -/
def radialFactor (t s : I → ℝ) : ℝ :=
  radialMin t * (radialMin s / radialMax s)^2 * (radialMax s - radialMin s)

omit [Nonempty I] in
/-- Moving one admissible amount of mass from b to a lowers its weighted
distance sum by exactly the difference of their squared distances times that amount. -/
theorem nearestSum_exchange (k : ℕ) (s q : I → ℝ) (a b : I)
    (ε : ℝ) (hε : 0 ≤ ε) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (hsum : ∑ i, q i = (k : ℝ)) (ha : q a + ε ≤ 1) (hb : ε ≤ q b) :
    Schoenberg.nearestSum k s + ε * (s b - s a) ≤ ∑ i, q i * s i := by
  classical
  by_cases hab : a = b
  · subst b
    simpa using Schoenberg.nearestSum_le_weighted_of_mass k s q hq0 hq1 hsum
  let u (i : I) := q i + (if a = i then ε else 0) - (if b = i then ε else 0)
  have hu0 (i) : 0 ≤ u i := by
    by_cases hi : a = i
    · subst i
      simpa [u, Ne.symm hab] using add_nonneg (hq0 a) hε
    by_cases hi' : b = i
    · subst i
      simpa [u, hab] using sub_nonneg.mpr hb
    simpa [u, hi, hi'] using hq0 i
  have hu1 (i) : u i ≤ 1 := by
    by_cases hi : a = i
    · subst i
      simpa [u, Ne.symm hab] using ha
    by_cases hi' : b = i
    · subst i
      simpa [u, hab] using (sub_le_self (q b) hε).trans (hq1 b)
    simpa [u, hi, hi'] using hq1 i
  have husum : ∑ i, u i = (k : ℝ) := by
    simp [u, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsum]
  have henergy : (∑ i, u i * s i) = (∑ i, q i * s i) + ε * s a - ε * s b := by
    simp [u, sub_mul, add_mul, ite_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h := Schoenberg.nearestSum_le_weighted_of_mass k s u hu0 hu1 husum
  rw [henergy] at h
  linarith

/-- Normalizing the squared coordinates of the second chain vector leaves a
fixed positive share at every source. The input radii s are already squared. -/
theorem radial_min_share_le (t s : I → ℝ) (ht : ∀ i, 0 < t i)
    (htsum : ∑ i, t i = 1) (hs : ∀ i, 0 < s i) (i : I) :
    radialMin t * (radialMin s / radialMax s)^2 ≤
      (t i / (s i)^2) / (∑ j, t j / (s j)^2) := by
  have hmin : 0 < radialMin s := radialMin_pos hs
  have hmax : 0 < radialMax s := hmin.trans_le (radialMin_le_radialMax s)
  have hminT : 0 < radialMin t := radialMin_pos ht
  have hden : 0 < ∑ j, t j / (s j)^2 :=
    Finset.sum_pos (fun j _ => div_pos (ht j) (sq_pos_of_pos (hs j))) Finset.univ_nonempty
  have hdenBound : (∑ j, t j / (s j)^2) ≤ 1 / (radialMin s)^2 := by
    rw [← htsum, div_eq_mul_inv, Finset.sum_mul]
    simp only [← div_eq_mul_inv]
    exact Finset.sum_le_sum (fun j _ => div_le_div_of_nonneg_left (ht j).le
      (sq_pos_of_pos hmin) (pow_le_pow_left₀ hmin.le (radialMin_le s j) 2))
  have hentry : radialMin t / (radialMax s)^2 ≤ t i / (s i)^2 := by
    calc
      _ ≤ (t i) / (radialMax s)^2 :=
        div_le_div_of_nonneg_right (radialMin_le t i) (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (ht i).le (sq_pos_of_pos (hs i))
        (pow_le_pow_left₀ (hs i).le (le_radialMax s i) 2)
  apply (le_div_iff₀ hden).mpr
  calc
    _ ≤ (radialMin t * (radialMin s / radialMax s)^2) * (1 / (radialMin s)^2) :=
      mul_le_mul_of_nonneg_left hdenBound (mul_nonneg hminT.le (sq_nonneg _))
    _ = radialMin t / (radialMax s)^2 := by field_simp
    _ ≤ _ := hentry

/-- The radial improvement of the nearest-distance lower bound for the column weights. -/
theorem nearestSum_add_radialFactor_le (k : ℕ) (t s q : I → ℝ)
    (ht : ∀ i, 0 < t i) (htsum : ∑ i,t i = 1) (hs : ∀ i, 0 < s i)
    (hmass : ∑ i,q i = (k : ℝ))
    (hlo : ∀ i, (t i / (s i)^2) / (∑ j, t j / (s j)^2) ≤ q i)
    (hhi : ∀ i, q i ≤ 1 - t i) :
    Schoenberg.nearestSum k s + radialFactor t s ≤ ∑ i, q i * s i := by
  let ε := radialMin t * (radialMin s / radialMax s)^2
  have hmin := radialMin_pos hs
  have hmax := hmin.trans_le (radialMin_le_radialMax s)
  have htmin := radialMin_pos ht
  have hε : 0 ≤ ε := mul_nonneg htmin.le (sq_nonneg _)
  have hlo' (i : I) : ε ≤ q i := (radial_min_share_le t s ht htsum hs i).trans (hlo i)
  have hratio : radialMin s / radialMax s ≤ 1 :=
    (div_le_one hmax).mpr (radialMin_le_radialMax s)
  have hr0 : 0 ≤ radialMin s / radialMax s := div_nonneg hmin.le hmax.le
  have hεle : ε ≤ radialMin t := by
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hratio) htmin.le).trans_eq (mul_one _)
  obtain ⟨a, ha⟩ := radialMin_attained s
  obtain ⟨b, hb⟩ := radialMax_attained s
  have h1 i : q i ≤ 1 := (hhi i).trans (sub_le_self _ (ht i).le)
  have ha1 : q a + ε ≤ 1 := by linarith [hhi a, hεle.trans (radialMin_le t a)]
  have he := nearestSum_exchange k s q a b ε hε (fun i => hε.trans (hlo' i)) h1 hmass ha1 (hlo' b)
  simpa only [radialFactor, ← ha, ← hb, ε] using he

theorem radialMin_equiv [Fintype J] [Nonempty J] (e : I ≃ J) (s : J → ℝ) :
    radialMin (fun i => s (e i)) = radialMin s := by
  obtain ⟨a, ha⟩ := radialMin_attained s
  obtain ⟨b, hb⟩ := radialMin_attained (fun i => s (e i))
  apply le_antisymm
  · rw [ha]
    simpa using radialMin_le (fun i => s (e i)) (e.symm a)
  · rw [hb]
    exact radialMin_le s (e b)

theorem radialMax_equiv [Fintype J] [Nonempty J] (e : I ≃ J) (s : J → ℝ) :
    radialMax (fun i => s (e i)) = radialMax s := by
  obtain ⟨a, ha⟩ := radialMax_attained s
  obtain ⟨b, hb⟩ := radialMax_attained (fun i => s (e i))
  apply le_antisymm
  · rw [hb]
    exact le_radialMax s (e b)
  · rw [ha]
    simpa using le_radialMax (fun i => s (e i)) (e.symm a)

theorem radialFactor_equiv [Fintype J] [Nonempty J] (e : I ≃ J) (t s : J → ℝ) :
    radialFactor (fun i => t (e i)) (fun i => s (e i)) = radialFactor t s := by
  simp only [radialFactor, radialMin_equiv, radialMax_equiv]

private theorem radialMin_square (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    radialMin (fun i => s i ^ 2) = (radialMin s)^2 := by
  obtain ⟨a, ha⟩ := radialMin_attained s
  obtain ⟨b, hb⟩ := radialMin_attained (fun i => s i ^ 2)
  apply le_antisymm
  · rw [ha]
    exact radialMin_le (fun i => s i ^ 2) a
  · rw [hb, ha]
    exact pow_le_pow_left₀ (hs a) (ha ▸ radialMin_le s b) 2

private theorem radialMax_square (s : I → ℝ) (hs : ∀ i, 0 ≤ s i) :
    radialMax (fun i => s i ^ 2) = (radialMax s)^2 := by
  obtain ⟨a, ha⟩ := radialMax_attained s
  obtain ⟨b, hb⟩ := radialMax_attained (fun i => s i ^ 2)
  apply le_antisymm
  · rw [hb, ha]
    exact pow_le_pow_left₀ (hs b) (ha ▸ le_radialMax s b) 2
  · rw [ha]
    exact le_radialMax (fun i => s i ^ 2) a

/-- For ordinary (unsquared) distances the coefficient is the fourth power
of the ratio of the nearest and farthest distances. -/
theorem radialFactor_normSq (t : I → ℝ) (α : I → ℂ) (w : ℂ) :
    radialFactor t (fun i => Complex.normSq (α i - w)) =
      radialMin t * (radialMin (fun i => ‖α i - w‖) /
                      radialMax (fun i => ‖α i - w‖))^4 *
        ((radialMax (fun i => ‖α i - w‖))^2 - (radialMin (fun i => ‖α i - w‖))^2) := by
  simp only [radialFactor, Complex.normSq_eq_norm_sq,
    radialMin_square (fun i => ‖α i - w‖) (fun _ => norm_nonneg _),
    radialMax_square (fun i => ‖α i - w‖) (fun _ => norm_nonneg _), ← div_pow]
  ring

theorem radialFactor_pos (t s : I → ℝ) (ht : ∀ i, 0 < t i) (hs : ∀ i, 0 < s i)
    (hspread : radialMin s < radialMax s) : 0 < radialFactor t s :=
  mul_pos (mul_pos (radialMin_pos ht) (sq_pos_of_pos
    (div_pos (radialMin_pos hs) ((radialMin_pos hs).trans hspread)))) (sub_pos.mpr hspread)

end SchoenbergStarter
