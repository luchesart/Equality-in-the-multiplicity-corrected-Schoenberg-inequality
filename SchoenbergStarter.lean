import SchoenbergStarter.ControlDeadbeat
import SchoenbergStarter.ControlFeedback
import SchoenbergStarter.ControlPolynomial
import SchoenbergStarter.ControlRealization
import SchoenbergStarter.ControlTriangle
import SchoenbergStarter.Isoperimetric
import SchoenbergStarter.IsoperimetricHull
import SchoenbergStarter.PolygonAngles
import SchoenbergStarter.PolygonBoundary
import SchoenbergStarter.PolygonEnergy
import SchoenbergStarter.PolygonInequality
import SchoenbergStarter.PolygonMetric
import SchoenbergStarter.PolygonOrder
import SchoenbergStarter.PolygonSharp
import SchoenbergStarter.PolygonTurns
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

-- Geometry and control applications.
#print axioms SchoenbergStarter.Control.centered_polygon_deadbeat
#print axioms SchoenbergStarter.Control.poleAtGain_iff
#print axioms SchoenbergStarter.Control.mem_positiveGainLocations_iff
#print axioms SchoenbergStarter.Control.feedback_denominator_degree
#print axioms SchoenbergStarter.Control.sharp_positive_feedback_count
#print axioms SchoenbergStarter.Control.feedback_gains_three
#print axioms SchoenbergStarter.Control.polynomial_input_realization
#print axioms SchoenbergStarter.Control.outputNulling_iterate
#print axioms SchoenbergStarter.Control.zero_output_iff
#print axioms SchoenbergStarter.Control.zeroing_input_iff
#print axioms SchoenbergStarter.Control.zero_dynamics_eq_compression
#print axioms SchoenbergStarter.Control.diagonal_resolvent
#print axioms SchoenbergStarter.Control.normalized_transfer
#print axioms SchoenbergStarter.Control.polynomial_transfer
#print axioms SchoenbergStarter.Control.equal_residue_numerator
#print axioms SchoenbergStarter.Control.equal_residue_coalescence_iff
#print axioms SchoenbergStarter.ControlTriangle.cubic_transfer
#print axioms SchoenbergStarter.ControlTriangle.pole_radius
#print axioms SchoenbergStarter.ControlTriangle.simple_poles
#print axioms SchoenbergStarter.ControlTriangle.three_stable_poles
#print axioms SchoenbergStarter.ControlTriangle.doubled_residues
#print axioms SchoenbergStarter.ControlTriangle.doubled_transfer
#print axioms SchoenbergStarter.ControlTriangle.split_distinct
#print axioms SchoenbergStarter.ControlTriangle.split_factorization
#print axioms SchoenbergStarter.ControlTriangle.split_roots
#print axioms SchoenbergStarter.ControlTriangle.split_zero_radius
#print axioms SchoenbergStarter.ControlTriangle.split_coprime_at_roots
#print axioms SchoenbergStarter.ControlTriangle.triangle_transfer_zeros
#print axioms SchoenbergStarter.ControlTriangle.original_double_zero
#print axioms SchoenbergStarter.ControlTriangle.split_locations
#print axioms SchoenbergStarter.Isoperimetric.polygonConstant_strict
#print axioms SchoenbergStarter.Isoperimetric.polynomial_noncollinear_support_iff
#print axioms SchoenbergStarter.Isoperimetric.regular_hull_vertices
#print axioms SchoenbergStarter.Isoperimetric.support_hull_equality_iff
#print axioms SchoenbergStarter.Isoperimetric.polynomial_hull_equality_iff
#print axioms SchoenbergStarter.Isoperimetric.polynomial_isoperimetric_iff
#print axioms SchoenbergStarter.PolygonAngles.exists_angle_scale
#print axioms SchoenbergStarter.PolygonAngles.angle_scale_perimeter
#print axioms SchoenbergStarter.PolygonMetric.regularVertex_of_edge_turns
#print axioms SchoenbergStarter.PolygonMetric.regularVertex_injOn
#print axioms SchoenbergStarter.PolygonMetric.card_regular_boundary
#print axioms SchoenbergStarter.PolygonMetric.regularVertex_common_power
#print axioms SchoenbergStarter.PolygonMetric.commonPower_iff_regularBoundary
#print axioms SchoenbergStarter.PolygonMetric.metric_equality_of_regularVertex
#print axioms SchoenbergStarter.PolygonEnergy.pair_bound
#print axioms SchoenbergStarter.PolygonEnergy.equal_turn
#print axioms SchoenbergStarter.PolygonEnergy.chord_bound
#print axioms SchoenbergStarter.PolygonEnergy.closed_bound
#print axioms SchoenbergStarter.PolygonInequality.edgeList_angle
#print axioms SchoenbergStarter.PolygonInequality.edgeList_displacement
#print axioms SchoenbergStarter.PolygonInequality.edgeList_energy
#print axioms SchoenbergStarter.PolygonInequality.edgeList_area2
#print axioms SchoenbergStarter.PolygonInequality.closed_iso_bound
#print axioms SchoenbergStarter.PolygonInequality.closed_iso_tight
#print axioms SchoenbergStarter.PolygonMetric.step_primitive
#print axioms SchoenbergStarter.PolygonMetric.regularVertex_closes
#print axioms SchoenbergStarter.PolygonMetric.signedArea_translate
#print axioms SchoenbergStarter.PolygonMetric.regularPolygon_signedArea
#print axioms SchoenbergStarter.PolygonMetric.regularPolygon_perimeter
#print axioms SchoenbergStarter.PolygonMetric.regularPolygon_metric_equality
#print axioms SchoenbergStarter.PolygonMetric.skipped_neighbour_right
#print axioms SchoenbergStarter.PolygonMetric.regular_hull_order_equality
#print axioms SchoenbergStarter.PolygonMetric.regular_support_left
#print axioms SchoenbergStarter.PolygonMetric.closed_iso_equality_iff_regularVertex
#print axioms SchoenbergStarter.PolygonMetric.closed_iso_sharp_support
#print axioms SchoenbergStarter.PolygonEnergy.displacement_append
#print axioms SchoenbergStarter.PolygonEnergy.area2_append
#print axioms SchoenbergStarter.PolygonEnergy.displacement_rotate
#print axioms SchoenbergStarter.PolygonEnergy.energy_rotate
#print axioms SchoenbergStarter.PolygonEnergy.angle_rotate
#print axioms SchoenbergStarter.PolygonEnergy.area2_rotate
#print axioms SchoenbergStarter.PolygonEnergy.tightPair_at
#print axioms SchoenbergStarter.PolygonEnergy.uniform_rotation_at
