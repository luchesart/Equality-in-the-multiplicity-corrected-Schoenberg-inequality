import SchoenbergStarter.BoundaryPrescribed

/-! The m = 2, k = 3 polynomial displayed after Proposition 5.2. -/
open Polynomial
open SchoenbergStarter.Boundary

namespace SchoenbergStarter.Audit

/-- The derivative factors into the inherited roots at ±1 and the remaining
critical points 0 (twice) and 3/7. -/
theorem boundary_m2_k3 :
    let p := trinomial 2 3 * boundaryFactor 2 3
    p.derivative = C 3 * X^2 * (X - 1) * (X + 1)^2 * (C 7 * X - C 3) ∧
      p.derivative.rootMultiplicity 0 = 2 := by
  dsimp only
  constructor
  · norm_num [trinomial, boundaryFactor, Finset.sum_range_succ,
      derivative_mul, derivative_pow, derivative_add, derivative_sub, map_ofNat]
    ring
  · exact (prescribed_boundary_factor 2 3 (by decide) (by decide)).2.2.2.1

end SchoenbergStarter.Audit
