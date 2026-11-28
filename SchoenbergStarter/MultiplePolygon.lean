import SchoenbergStarter.CircleMoments
import PolynomialGeometry.CompressionDet
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Recovering ordinary moments on the unit circle from the single genuine critical position. -/

open scoped BigOperators ComplexConjugate
open Polynomial PolynomialGeometry

noncomputable section

namespace SchoenbergStarter

/-- On a common circle the reciprocals are the conjugate displacements divided
by the squared radius. Thus any equidistant genuine position is the barycentre. -/
theorem equidistant_root_is_barycenter {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hs : ∑ i, t i = 1) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hw : w ∈ (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots)
    (hr : ∀ i, ‖α i - w‖ = ‖α 0 - w‖) :
    w = ∑ i, (t i : ℂ) * α i := by
  classical
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  have hmass : Source.mass Finset.univ (fun i => (t i : ℂ)) ≠ 0 := by
    simp [Source.mass, ← Complex.ofReal_sum,hs]
  have hm : (∑ i, (t i : ℂ) / (w-α i)) = 0 := by
    change w ∈ q.roots at hw
    have hq0 : q ≠ 0 := fun h => by simp [h] at hw
    have hroot : q.IsRoot w := (Polynomial.mem_roots hq0).mp hw
    simpa only [Nat.zero_add,pow_one] using
      (Source.moments_vanish_of_numerator_dvd Finset.univ α (fun i => (t i : ℂ))
        w 1 hmass (fun i _ => hsep i) (by simpa using dvd_iff_isRoot.mpr hroot) 0 (by decide))
  have hrad (i) : Complex.normSq (w-α i) = Complex.normSq (w-α 0) := by
    simp only [Complex.normSq_eq_norm_sq, norm_sub_rev w, hr i]
  have hrec (i) : (t i : ℂ) * conj (w-α i) =
      (Complex.normSq (w-α 0) : ℂ) * ((t i : ℂ)/(w-α i)) := by
    rw [← hrad i, ← Complex.mul_conj]
    field_simp [sub_ne_zero.mpr (hsep i)]
  have hz : (∑ i, (t i : ℂ) * conj (w-α i)) = 0 := by
    simp_rw [hrec]
    rw [← Finset.mul_sum, hm,mul_zero]
  have h := congrArg (fun z : ℂ => conj z) hz
  simp only [map_sum,map_mul,Complex.conj_ofReal,Complex.conj_conj,map_zero,mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, hs, Complex.ofReal_one,
    one_mul] at h
  exact sub_eq_zero.mp h

/-- Translate the centre to zero and divide by the displacement of the zeroth source.
The resulting ordinary moments are conjugates of scaled reciprocal moments. -/
theorem normalized_source_moments {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hs : ∑ i, t i = 1) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hroots : (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      Multiset.replicate d w) (hequidist : ∀ i, ‖α i-w‖ = ‖α 0-w‖) :
    let u := fun i => (w-α i)/(w-α 0)
    (∀ i, ‖u i‖ = 1) ∧
    ∀ j : ℕ, 0 < j → j < d+1 → ∑ i, (t i : ℂ) * u i ^ j = 0 := by
  classical
  let u := fun i => (w-α i)/(w-α 0)
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  have hmass : Source.mass Finset.univ (fun i => (t i : ℂ)) ≠ 0 := by
    simp [Source.mass, ← Complex.ofReal_sum,hs]
  have hnorm (i) : ‖u i‖ = 1 := by
    rw [show u i = (w-α i)/(w-α 0) from rfl, norm_div, norm_sub_rev w,
      norm_sub_rev w, hequidist, div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hsep 0).symm))]
  refine ⟨hnorm, ?_⟩
  intro j hj hbound
  have hdiv : (X-C w)^d ∣ q := by
    convert Polynomial.pow_rootMultiplicity_dvd q w using 2
    rw [← Polynomial.count_roots,show q.roots = _ from hroots,Multiset.count_replicate_self]
  have hm := Source.moments_vanish_of_numerator_dvd Finset.univ α (fun i => (t i : ℂ)) w d
    hmass (fun i _ => hsep i) hdiv (j-1) (by omega)
  rw [show j-1+1 = j by omega] at hm
  have hconj (i) : conj (u i) = (w-α 0)/(w-α i) := by
    rw [← Complex.inv_eq_conj (hnorm i)]
    exact inv_div _ _
  have ht : (∑ i, (t i : ℂ) * conj (u i)^j) = 0 := by
    calc
      _ = (w-α 0)^j * ∑ i, (t i : ℂ)/(w-α i)^j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hconj, div_pow]
        ring
      _ = 0 := by rw [hm,mul_zero]
  have h := congrArg (fun v : ℂ => conj v) ht
  simpa only [map_sum,map_mul,map_pow, Complex.conj_ofReal, Complex.conj_conj,map_zero] using h

/-- Equal powers of ratios on the normalized circle give equal powers of translated sources. -/
private theorem displacement_powers {d : ℕ} (α : Fin (d+1) → ℂ) (w : ℂ) (hsep : w ≠ α 0)
    (u : Fin (d+1) → ℂ) (hu : ∀ i, u i = (w-α i)/(w-α 0))
    (hr : ∀ i b, (u i / u b)^(d+1) = 1) :
    ∀ i, (α i-w)^(d+1) = (α 0-w)^(d+1) := by
  have hden : w-α 0 ≠ 0 := sub_ne_zero.mpr hsep
  have hu0 : u 0 = 1 := by rw [hu, div_self hden]
  intro i
  have h := hr i 0
  rw [hu0,div_one,hu,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hden)] at h
  calc
    _ = (-1 : ℂ)^(d+1) * (w-α i)^(d+1) := by
      rw [← mul_pow]; congr 1; ring
    _ = (-1 : ℂ)^(d+1) * (w-α 0)^(d+1) := by rw [h]
    _ = _ := by rw [← mul_pow]; congr 1; ring

/-- When all genuine zeros coincide and every source is at the same distance
from that point, the masses agree and the sources have a common translated power. -/
theorem single_position_regular {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hroots : (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots =
      Multiset.replicate d w) (hequidist : ∀ i, ‖α i-w‖ = ‖α 0-w‖) :
    (∀ i, t i = 1 / (d+1 : ℝ)) ∧ ∀ i, (α i-w)^(d+1) = (α 0-w)^(d+1) := by
  let u : Fin (d+1) → ℂ := fun i => (w-α i)/(w-α 0)
  obtain ⟨hun, hm⟩ := normalized_source_moments α t hs w hsep hroots hequidist
  obtain ⟨ht, hp⟩ := circle_moments_rigidity u t hpos hs hun hm
  exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using ht,
    displacement_powers α w (hsep 0) u (fun _ => rfl) hp⟩

end SchoenbergStarter
