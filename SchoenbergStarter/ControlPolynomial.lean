import SchoenbergStarter.ControlRealization
import SchoenbergStarter.ActualPolynomial

/-! A realization constructed directly from a polynomial, and the finite-time
evolution of its state under the input that keeps the output zero. -/

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
open Polynomial Matrix PolynomialGeometry

namespace SchoenbergStarter.Control

/-- Start with the polynomial alone: its distinct roots index the state and their
actual multiplicities determine the input. The realized transfer is its normalized
logarithmic derivative at every nonpole. -/
theorem polynomial_input_realization (p : ℂ[X]) (hd : 0 < p.natDegree) :
    ∃ (d : ℕ) (e : Fin (d+1) ≃ ↥p.roots.toFinset),
      let α := fun i => (e i : ℂ)
      let b := CompressionDet.normalizedSource d (rootWeight (fun i => p.roots.count (e i : ℂ)))
      ∀ z : ℂ, p.eval z ≠ 0 →
        output b (toEuclideanLin ((z • (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) - diagonal α)⁻¹)
          (WithLp.toLp 2 b)) = p.derivative.eval z / (p.natDegree * p.eval z) := by
  classical
  obtain ⟨d, e, hpos, _, hfac⟩ := exists_root_enumeration p hd
  refine ⟨d, e, ?_⟩
  dsimp only
  intro z hz
  have hp : p ≠ 0 := by intro he; simp [he] at hd
  have hsep (i : Fin (d+1)) : z ≠ (e i : ℂ) := by
    intro he
    apply hz
    rw [he]
    exact isRoot_of_mem_roots (Multiset.mem_toFinset.mp (e i).property)
  have ht := polynomial_transfer (fun i => (e i : ℂ)) (fun i => p.roots.count (e i : ℂ))
    hpos p.leadingCoeff (leadingCoeff_ne_zero.mpr hp) z hsep
  dsimp only at ht
  rw [← hfac] at ht
  exact ht

/-- The closed state step for the unique input enforcing zero next output. -/
def outputNullingStep {d : ℕ} (b α : Fin (d+1) → ℂ) (x : State d) : State d :=
  stateStep b α x (-output b (toEuclideanLin (diagonal α) x))

/-- All sampled states of an initially output-zero trajectory coincide with the
powers of the compressed diagonal operator, in the original state coordinates. -/
theorem outputNulling_iterate {d : ℕ} (b α : Fin (d+1) → ℂ)
    (hb : ∑ i, star (b i) * b i = 1) (n : ℕ) (x : sourcePerp b) :
    (outputNullingStep b α)^[n] x.val = ((compressionOp b α ^ n) x).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]
    exact zero_dynamics_eq_compression b α hb _

end SchoenbergStarter.Control
