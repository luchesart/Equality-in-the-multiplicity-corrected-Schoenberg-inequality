import SchoenbergStarter.ControlDeadbeat
import SchoenbergStarter.ControlPolynomial
import SchoenbergStarter.ControlTriangle

/-! Two samples are necessary and sufficient for the actual stable cubic in the paper. -/

noncomputable section
open scoped BigOperators
open Polynomial PolynomialGeometry
open SchoenbergStarter.Control SchoenbergStarter.ControlTriangle

namespace SchoenbergStarter.Audit

/-- Enumerate the actual roots of X³−1/8 with no separately supplied poles. -/
def stableTrianglePoles : Fin 3 ≃ ↥polePolynomial.roots.toFinset :=
  (polePolynomial.roots.toFinset.equivFinOfCardEq three_stable_poles.1).symm

/-- The actual zero-output feedback state of the stable cubic reaches zero
after two samples for every initial state with zero measured output. At least
one such initial state is still nonzero after one sample. -/
theorem stable_triangle_deadbeat :
    let α := fun i : Fin 3 => (stableTrianglePoles i : ℂ)
    let b := uniformInput 2
    let H := compressionOp b α
    H^2 = 0 ∧ H ≠ 0 ∧
    (∀ x : State 2, output b x = 0 → (outputNullingStep b α)^[2] x = 0) ∧
    ∃ x : State 2, output b x = 0 ∧ outputNullingStep b α x ≠ 0 := by
  let α := fun i : Fin 3 => (stableTrianglePoles i : ℂ)
  let b := uniformInput 2
  let H := compressionOp b α
  have ha : Function.Injective α := Subtype.val_injective.comp stableTrianglePoles.injective
  have hp (i : Fin 3) : α i ^ 3 = 1/8 := by
    have h := isRoot_of_mem_roots (Multiset.mem_toFinset.mp (stableTrianglePoles i).property)
    change polePolynomial.eval (α i) = 0 at h
    simpa [polePolynomial, sub_eq_zero] using h
  obtain ⟨hz, y, hy⟩ := centered_polygon_deadbeat (d := 2) (by decide) α ha (1/8) (by norm_num) hp
  change H^2 = 0 at hz
  have hny : H y ≠ 0 := by simpa [H,b] using hy
  have hb := CompressionDet.normalizedSource_normalized 2 (fun _ => 1) (by simp)
  refine ⟨hz, fun he => hny (by change H = 0 at he; rw [he]; rfl), ?_, y.val, (zero_output_iff b y.val).mpr y.property, ?_⟩
  · intro x hx
    let v : sourcePerp b := ⟨x,(zero_output_iff b x).mp hx⟩
    change (outputNullingStep b α)^[2] v.val = 0
    rw [outputNulling_iterate b α hb, hz]
    rfl
  · change outputNullingStep b α y.val ≠ 0
    rw [show outputNullingStep b α y.val = (H y).val from zero_dynamics_eq_compression b α hb y]
    exact fun hy0 => hny (Subtype.ext hy0)

end SchoenbergStarter.Audit
