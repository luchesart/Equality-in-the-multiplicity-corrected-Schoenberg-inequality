import SchoenbergStarter.GroupedEquality
import SchoenbergStarter.PolygonConverse

/-! # Equality in the polynomial inequality

The theorem takes an arbitrary complex polynomial. Its spectrum and root
multiplicities are recovered internally, including a possible leading scalar.
Equal normalized masses imply equal integer multiplicities, which turn the
regular-polygon root product into a positive power of a translated binomial. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry

namespace SchoenbergStarter

/-- Equal relative root masses give the same integer multiplicity. -/
private theorem rootWeight_injective_values {I : Type*} [Fintype I] [Nonempty I]
    (m : I → ℕ) (hm : ∀ i, 0 < m i) (i j : I) (h : rootWeight m i = rootWeight m j) :
    m i = m j := by
  have hsum : (∑ z, m z) ≠ 0 := (Finset.sum_pos (fun z _ => hm z) Finset.univ_nonempty).ne'
  have hs : (((∑ z, m z) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hsum
  change (m i : ℝ)/((∑ z, m z : ℕ) : ℝ) = (m j : ℝ)/((∑ z, m z : ℕ) : ℝ) at h
  exact_mod_cast (div_left_inj' hs).mp h

/-- Full polynomial equality classification for the multiplicity-corrected
Schoenberg inequality. Collinear support permits arbitrary multiplicities.
In the noncollinear case the roots form a regular polygon and all have the
same multiplicity. -/
theorem polynomial_equality_iff (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    polynomialDeficit p = polynomialCorrection p ↔
      SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ)) ∨
      ∃ (K m : ℕ) (w A B : ℂ), 3 ≤ K ∧ 0 < m ∧ A ≠ 0 ∧ B ≠ 0 ∧
        p = C A * ((X-C w)^K-C B)^m := by
  classical
  obtain ⟨d,e,hm,_,hp⟩ := exists_root_enumeration p (by omega)
  let α : Fin (d+1) → ℂ := fun i => e i
  let m : Fin (d+1) → ℕ := fun i => p.roots.count (α i)
  let t := rootWeight m
  let c := rootCentroid p
  let q := Source.numerator Finset.univ α (fun i => (t i : ℂ))
  change ∀ i, 0 < m i at hm
  change p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ α m at hp
  have hα : Function.Injective α := Subtype.val_injective.comp e.injective
  have hp0 : p ≠ 0 := fun h => by simp [h] at hn
  have ha := leadingCoeff_ne_zero.mpr hp0
  have hs : ∑ i, t i = 1 := sum_rootWeight m hm
  have hc : c = ∑ i, (t i : ℂ) * α i :=
    (congrArg rootCentroid hp).trans (source_centroid α m p.leadingCoeff ha)
  have hc0 : ∑ i, (t i : ℂ) * (α i-c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul, hc, sub_self]
  have hg := genuine_derivative_roots_eq α hα m hm p.leadingCoeff ha
  have hΔ := polynomial_deficit_eq α m hm p.leadingCoeff ha c
  have hv := source_variance α m p.leadingCoeff ha
  dsimp only at hg hΔ hv
  rw [← hp] at hg hΔ hv
  have hcorr : polynomialCorrection p = correction α q.roots := by
    calc
      _ = correction α (genuineCriticalRoots p) :=
        (correction_equiv e (fun z : ↥p.roots.toFinset => (z : ℂ)) (genuineCriticalRoots p)).symm
      _ = _ := congrArg (correction α) hg
  have hdef : polynomialDeficit p = groupedDeficit α t c := by
    unfold polynomialDeficit
    rw [hv]
    exact hΔ
  have hlocal := grouped_equality_iff α hα t (rootWeight_pos m hm) hs c hc0
  have hline : SourceLine α ↔ SourceLine (fun z : ↥p.roots.toFinset => (z : ℂ)) :=
    sourceLine_reindex e (fun z : ↥p.roots.toFinset => (z : ℂ))
  constructor
  · intro heq
    rw [hcorr,hdef] at heq
    rcases hlocal.mp heq.symm with hl | ⟨w,B,hK,hB,ht,hpow⟩
    · exact Or.inl (hline.mp hl)
    · have hequal : m = fun _ => m 0 := funext fun i =>
        rootWeight_injective_values m hm i 0 ((ht i).trans (ht 0).symm)
      refine Or.inr ⟨d+1,m 0,w,p.leadingCoeff,B,hK,hm 0,ha,hB, hp.trans ?_⟩
      exact (congrArg (fun k => C p.leadingCoeff * Source.sourcePolynomial Finset.univ α k)
        hequal).trans (polygon_factorization_of_common_power α hα w B p.leadingCoeff
          (Nat.succ_pos d) hpow)
  · rintro (hl | ⟨K,m',w,A,B,hK,hm',hA,hB,rfl⟩)
    · rw [hcorr,hdef]
      exact (hlocal.mpr (Or.inl (hline.mpr hl))).symm
    · exact polygon_polynomial_equality K m' hK hm' w B A hB hA

end SchoenbergStarter
