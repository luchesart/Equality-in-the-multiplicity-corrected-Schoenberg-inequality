import PolynomialGeometry
import SchoenbergStarter.RegularPolygon
import SchoenbergStarter.StepOne
import SchoenbergStarter.CubicCheck
import SchoenbergStarter.RadialPolynomial
import SchoenbergStarter.PolynomialClassification
import SchoenbergStarter.BoundaryPrescribed
import SchoenbergStarter.BoundarySupport
import SchoenbergStarter.BoundaryCrossingCount
import SchoenbergStarter.CriticalCenter

/-! # Reused ingredients for the Schoenberg equality paper

The project proves the equality classification and both boundary propositions.
See README.md for the paper correspondence and build instructions. -/

-- The derivative splits into the genuine numerator and the inherited root factors.
#print axioms PolynomialGeometry.Source.derivative_sourcePolynomial

-- A distinct source of nonzero weight is not a root of the grouped numerator.
#print axioms PolynomialGeometry.Source.numerator_ne_zero_at_source

-- The normalized numerator is monic of degree one less than the number of sources.
#print axioms PolynomialGeometry.Source.numerator_isMonicOfDegree

-- A zero of order at least r gives the first r vanishing reciprocal moments.
#print axioms PolynomialGeometry.Source.moments_vanish_of_numerator_dvd

-- Integer multiplicities give the polynomial and its cleared logarithmic derivative.
#print axioms PolynomialGeometry.PolynomialRecovery.integer_source_polynomial

-- Off the sources this is the identity for the ordinary logarithmic derivative.
#print axioms PolynomialGeometry.PolynomialRecovery.logarithmic_derivative_of_identity

-- The positive-weight grouped numerator is the characteristic polynomial of the compression.
#print axioms PolynomialGeometry.CompressionDet.positive_weight_compression_charpoly

-- The copy coordinates preserve the Hermitian inner product.
#print axioms PolynomialGeometry.CopyEquivalence.copyCoordinateEquiv_unitary

-- The operator splits into grouped compression and inherited scalar modes.
#print axioms PolynomialGeometry.CopyEquivalence.copyCoordinateEquiv_block_action

-- The inherited zero-sum space of a group with r+1 copies has dimension r.
#print axioms PolynomialGeometry.Copies.inherited_dimension

-- The normalized regular polygon consists of precisely K distinct roots on the unit circle.
#print axioms WeightedRadius.center_nodes

-- Step 1 of the equality paper, with an example whose correction is positive.
#print axioms SchoenbergStarter.grouped_corrected_inequality
#print axioms SchoenbergStarter.polynomial_corrected_schoenberg
#print axioms SchoenbergStarter.cubic_correction_check

-- Step 2: the residual around an individual multiple genuine critical point.
#print axioms SchoenbergStarter.grouped_radial_gap
#print axioms SchoenbergStarter.polynomial_radial_gap
#print axioms SchoenbergStarter.polynomial_strict_of_radial_spread
#print axioms SchoenbergStarter.polynomial_roots_equidistant_of_equality

-- Steps 3 and 4, including both converse implications.
#print axioms SchoenbergStarter.simple_equality_line
#print axioms SchoenbergStarter.equidistant_root_is_barycenter
#print axioms SchoenbergStarter.circle_moments_rigidity
#print axioms SchoenbergStarter.single_position_regular
#print axioms SchoenbergStarter.sourceLine_grouped_zero
#print axioms SchoenbergStarter.polygon_polynomial_equality
#print axioms SchoenbergStarter.grouped_equality_iff
#print axioms SchoenbergStarter.polynomial_equality_iff

-- Proposition 5.2. Reconstruction, the first surviving coefficient, and the roots.
#print axioms SchoenbergStarter.Boundary.boundaryFactor_spec
#print axioms SchoenbergStarter.Boundary.boundaryFactor_rootMultiplicity
#print axioms SchoenbergStarter.Boundary.normalized_product_derivative_ne_zero
#print axioms SchoenbergStarter.Boundary.normalized_factor_unique
#print axioms SchoenbergStarter.Boundary.trinomial_product_jet
#print axioms SchoenbergStarter.Boundary.trinomial_root_geometry
#print axioms SchoenbergStarter.Boundary.prescribed_boundary_factor

-- Proposition 5.1: counting distinct unit inputs, and attaining the bound in every degree.
#print axioms SchoenbergStarter.Crossing.disk_boundary_ray
#print axioms SchoenbergStarter.Crossing.rational_boundary_values
#print axioms SchoenbergStarter.Crossing.nonnegative_boundary_set_bound
#print axioms SchoenbergStarter.Crossing.sharp_disk_polynomial
#print axioms SchoenbergStarter.Crossing.boundary_crossing_bound
#print axioms SchoenbergStarter.Crossing.boundary_crossing_attainment
#print axioms SchoenbergStarter.Crossing.sharp_boundary_count

-- Polynomial form of the centroid argument used in the quintic example.
#print axioms SchoenbergStarter.multiple_position_eq_centroid
#print axioms SchoenbergStarter.polynomial_strict_of_two_multiple_positions
