import SchoenbergStarter.SourceChainSchur
import SchoenbergStarter.RadialFiber
import SchoenbergStarter.SchurAccounting

/-! A single repeated zero strengthens its own column group. Other groups
still contribute their full distance corrections. -/

open scoped BigOperators Matrix
open Polynomial Matrix PolynomialGeometry PolynomialGeometry.CompressionDet

namespace SchoenbergStarter

/-- Lower bound for the residual at a zero of multiplicity at least two of the
actual normalized numerator, away from the sources. -/
theorem grouped_radial_gap {d : ℕ} (α : Fin (d+1) → ℂ) (t : Fin (d+1) → ℝ)
    (hpos : ∀ i, 0 < t i) (hs : ∑ i, t i = 1) (c : ℂ)
    (hc : ∑ i, (t i : ℂ) * (α i-c) = 0) (w : ℂ) (hsep : ∀ i, w ≠ α i)
    (hm : 2 ≤ (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.count w) :
    correction α (Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots +
        radialFactor t (fun i => Complex.normSq (α i-w)) ≤
      (∑ i, (1-2*t i)*Complex.normSq (α i-c)) -
        (((Source.numerator Finset.univ α (fun i => (t i : ℂ))).roots.map
          (fun z => Complex.normSq (z-c))).sum) := by
  classical
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  change 2 ≤ q.roots.count w at hm
  have hq0 : q ≠ 0 := by
    rintro h
    simp [h] at hm
  have hdvd : (X-C w)^2 ∣ q :=
    (Polynomial.le_rootMultiplicity_iff hq0).mp (by simpa only [Polynomial.count_roots] using hm)
  let b := normalizedSource d t
  obtain ⟨Q, y, hQ, hbQ, htri, hsupp, _, hker, hx⟩ :=
    radial_source_columns α t hpos hs w hsep hdvd
  let H := Qᴴ * diagonal α * Q
  let L := fun j => H j j
  let s := Finset.univ.filter (fun j => L j = w)
  let δ := radialFactor t (fun i => Complex.normSq (α i-w))
  have hroots : q.roots = Finset.univ.val.map L := numerator_roots_diagonal α t hpos Q hQ hbQ htri
  have hsize : 2 ≤ s.card := by
    rwa [hroots, count_diagonal_fiber] at hm
  have hwmem : w ∈ Finset.univ.image L := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
  have hb := normalizedSource_normalized d t hpos
  have hweight (i) : Complex.normSq (b i) = t i := by
    apply Complex.ofReal_injective
    rw [Complex.normSq_eq_conj_mul_self]
    simpa [b, hs, Complex.star_def] using normalizedSource_weight d t hpos i
  have hl := lifted_sourceRow α b Q hb hQ hbQ
  have hstrong := radial_fiber_bound α b t w Q s y hsize hpos hs hb hweight hQ hbQ hsep
    (fun j hj => hsupp j (fun hjw => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjw⟩))) hker hx
  have hbudget := correction_add_allowance_le α L (residualEnergy H)
    (fun z => if z = w then δ else 0) (by
      intro z _
      by_cases hz : z = w
      · subst z
        simpa only [if_pos rfl] using
          hstrong.trans_eq (fiber_ambient_eq α b Q H hQ (sourceRow α b Q) hl w)
      · simpa only [if_neg hz, add_zero] using
          nearest_le_fiber_energy α b Q H hQ (sourceRow α b Q) hl z)
  change correction α q.roots + δ ≤ _
  rw [← sum_residualEnergy α t hpos hs c hc Q hQ hbQ htri, hroots]
  simpa [hwmem] using hbudget

end SchoenbergStarter
