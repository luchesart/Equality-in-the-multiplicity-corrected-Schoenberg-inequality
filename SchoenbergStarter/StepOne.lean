import SchoenbergStarter.PolynomialDeficit
import SchoenbergStarter.ActualPolynomial
import SchoenbergStarter.Grouped

/-! The corrected Schoenberg inequality for a polynomial supplied as the only input. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry

namespace SchoenbergStarter

/-- Critical roots which are not inherited, with their actual derivative multiplicities. -/
def genuineCriticalRoots (p : ℂ[X]) : Multiset ℂ :=
  p.derivative.roots.filter fun w => p.eval w ≠ 0

/-- For each distinct genuine critical position of order r, take the sum of
the r−1 smallest squared distances to *distinct* polynomial roots. -/
def polynomialCorrection (p : ℂ[X]) : ℝ :=
  correction (fun z : ↥p.roots.toFinset => (z : ℂ)) (genuineCriticalRoots p)

/-- Original centred second-moment deficit of a polynomial and its derivative. -/
def polynomialDeficit (p : ℂ[X]) : ℝ :=
  ((p.natDegree : ℝ) - 2) * rootVariance p -
    (p.derivative.roots.map fun w => Complex.normSq (w - rootCentroid p)).sum

/-- Multiplicity-corrected Schoenberg inequality. The roots, their
multiplicities, the centroid, and both sides are determined by p. -/
theorem polynomial_corrected_schoenberg (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    polynomialCorrection p ≤ polynomialDeficit p := by
  classical
  obtain ⟨d, e, hm, _, hp⟩ := exists_root_enumeration p (by omega)
  let α (i : Fin (d+1)) : ℂ := e i
  let m (i : Fin (d+1)) := p.roots.count (α i)
  let q := Source.numerator Finset.univ α (fun i => (rootWeight m i : ℂ))
  let c := rootCentroid p
  change ∀ i, 0 < m i at hm
  change p = C p.leadingCoeff * Source.sourcePolynomial Finset.univ α m at hp
  have hα : Function.Injective α := Subtype.val_injective.comp e.injective
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hn
  have ha := leadingCoeff_ne_zero.mpr hp0
  have hc : c = ∑ i, (rootWeight m i : ℂ) * α i :=
    (congrArg rootCentroid hp).trans (source_centroid α m _ ha)
  have hs := sum_rootWeight m hm
  have hc0 : ∑ i, (rootWeight m i : ℂ) * (α i - c) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← hc, ← Complex.ofReal_sum, hs, Complex.ofReal_one, one_mul, sub_self]
  have hbound := grouped_corrected_inequality α (rootWeight m) (rootWeight_pos m hm) hs c hc0
  have hg := genuine_derivative_roots_eq α hα m hm p.leadingCoeff ha
  have hΔ := polynomial_deficit_eq α m hm p.leadingCoeff ha c
  have hv := source_variance α m p.leadingCoeff ha
  dsimp only at hg hΔ hv
  rw [← hp] at hg hΔ hv
  calc
    polynomialCorrection p = correction α (genuineCriticalRoots p) :=
      (correction_equiv e (fun z : ↥p.roots.toFinset => (z : ℂ)) (genuineCriticalRoots p)).symm
    _ = correction α q.roots := congrArg (correction α) hg
    _ ≤ _ := hbound
    _ = polynomialDeficit p := by
      unfold polynomialDeficit
      rw [hv]
      exact hΔ.symm

end SchoenbergStarter
