import FootCurvature

open HeatKernel.FirstFoot

-- Border
#print axioms FootCurvature.normalize
#print axioms FootCurvature.higher_minor
#print axioms FootCurvature.adjusted_response

-- Bounds
#print axioms FootCurvature.Bound.regular
#print axioms FootCurvature.Bound.zero
#print axioms FootCurvature.Bound.add
#print axioms FootCurvature.Bound.scale
#print axioms FootCurvature.product_bound
#print axioms FootCurvature.Bound.remainder

-- Branches
#print axioms FootCurvature.back_deriv
#print axioms FootCurvature.jump_deriv
#print axioms FootCurvature.rectangle
#print axioms FootCurvature.block
#print axioms FootCurvature.gain_neg
#print axioms FootCurvature.gain_pos
#print axioms FootCurvature.dip

-- Chord
#print axioms FootCurvature.second_mean
#print axioms FootCurvature.chord

-- ChordLimit
#print axioms FootCurvature.chord_limit

-- Collapse
#print axioms FootCurvature.fixed_comparison
#print axioms FootCurvature.collapse

-- Compare
#print axioms FootCurvature.stationary
#print axioms FootCurvature.lane_expansion
#print axioms FootCurvature.remove_offset
#print axioms FootCurvature.wall_identity
#print axioms FootCurvature.bend_exact

-- Continuous
#print axioms FootCurvature.continuous_bend
#print axioms FootCurvature.continuous_edge

-- Correction
#print axioms FootCurvature.adjust_first
#print axioms FootCurvature.adjust_expansion
#print axioms FootCurvature.lead_slope

-- Crossings
#print axioms FootCurvature.crossings
#print axioms FootCurvature.early_crossings

-- Equivalence
#print axioms FootCurvature.endpoint_test
#print axioms FootCurvature.HalfLines.test
#print axioms FootCurvature.AllMixtures.test
#print axioms FootCurvature.sharp

-- Extraction
#print axioms FootCurvature.spike_sum
#print axioms FootCurvature.spike_rapid
#print axioms FootCurvature.spike_value
#print axioms FootCurvature.stretch_twice
#print axioms FootCurvature.tilt_rapid
#print axioms FootCurvature.tilt_value
#print axioms FootCurvature.Response.extract

-- Gaussian
#print axioms FootCurvature.atom_identity
#print axioms FootCurvature.row_expansion
#print axioms FootCurvature.row_rapid
#print axioms FootCurvature.tail_rapid
#print axioms FootCurvature.tail_identity
#print axioms FootCurvature.gap_lower
#print axioms FootCurvature.tail_bound

-- Initial
#print axioms FootCurvature.tail_one
#print axioms FootCurvature.initial
#print axioms FootCurvature.zero_lead
#print axioms FootCurvature.positive_lead

-- Inner
#print axioms FootCurvature.adjust_at
#print axioms FootCurvature.adjust_low
#print axioms FootCurvature.inner_response

-- Leading
#print axioms FootCurvature.factor_zero
#print axioms FootCurvature.value_product
#print axioms FootCurvature.Lead.constant
#print axioms FootCurvature.Lead.add
#print axioms FootCurvature.Lead.scalar
#print axioms FootCurvature.Lead.smul
#print axioms FootCurvature.Lead.mul

-- Linear
#print axioms FootCurvature.intermediate
#print axioms FootCurvature.linear_limit

-- Local
#print axioms FootCurvature.past
#print axioms FootCurvature.start
#print axioms FootCurvature.critical_pos
#print axioms FootCurvature.local_roots

-- Minors
#print axioms FootCurvature.pivot_response
#print axioms FootCurvature.minor_response

-- Necessity
#print axioms FootCurvature.uniform_loss
#print axioms FootCurvature.necessary

-- Numerator
#print axioms FootCurvature.anchor
#print axioms FootCurvature.joined_expansion
#print axioms FootCurvature.weighted_expansion

-- Outer
#print axioms FootCurvature.normalized_sum
#print axioms FootCurvature.normalized_response

-- Pattern
#print axioms FootCurvature.roots

-- Physical
#print axioms FootCurvature.dual_time
#print axioms FootCurvature.kappa_pos
#print axioms FootCurvature.bend_limit
#print axioms FootCurvature.slope_at
#print axioms FootCurvature.edge_limit

-- Pure
#print axioms FootCurvature.Response.agree
#print axioms FootCurvature.Response.scalar
#print axioms FootCurvature.propagated
#print axioms FootCurvature.other_response

-- Quadratic
#print axioms FootCurvature.Quadratic.of_deriv
#print axioms FootCurvature.Quadratic.first
#print axioms FootCurvature.Quadratic.mul
#print axioms FootCurvature.Quadratic.constant
#print axioms FootCurvature.Quadratic.pow
#print axioms FootCurvature.Quadratic.scale

-- Rate
#print axioms FootCurvature.second_limit
#print axioms FootCurvature.curvature_pos
#print axioms FootCurvature.base_eq
#print axioms FootCurvature.rate_limit

-- Ratios
#print axioms FootCurvature.root_ratio
#print axioms FootCurvature.small

-- Remove
#print axioms FootCurvature.Three.remove
#print axioms FootCurvature.Quadratic.unique_left
#print axioms FootCurvature.Quadratic.arg_mul

-- Rescale
#print axioms FootCurvature.Lead.up
#print axioms FootCurvature.Lead.higher
#print axioms FootCurvature.Lead.times
#print axioms FootCurvature.Lead.sum
#print axioms FootCurvature.Lead.response
#print axioms FootCurvature.Response.add
#print axioms FootCurvature.Response.smul
#print axioms FootCurvature.Response.mul
#print axioms FootCurvature.Response.sum

-- Scale
#print axioms FootCurvature.scale_pos
#print axioms FootCurvature.lane_pos
#print axioms FootCurvature.edge_neg
#print axioms FootCurvature.critical_limit
#print axioms FootCurvature.convex_early
#print axioms FootCurvature.critical_zero
#print axioms FootCurvature.early

-- Selected
#print axioms FootCurvature.scaled_limit
#print axioms FootCurvature.limits
#print axioms FootCurvature.ratio_limit

-- Sine
#print axioms FootCurvature.sinc_expansion
#print axioms FootCurvature.sin_linear
#print axioms FootCurvature.denominator_expansion

-- Three
#print axioms FootCurvature.Three.add
#print axioms FootCurvature.Three.scale
#print axioms FootCurvature.Three.zero
#print axioms FootCurvature.Three.raise
#print axioms FootCurvature.expand_three

-- Triangular
#print axioms FootCurvature.convert_row

-- Wall
#print axioms FootCurvature.first
#print axioms FootCurvature.second
#print axioms FootCurvature.tangent
#print axioms FootCurvature.at_end
#print axioms FootCurvature.density_agrees
#print axioms FootCurvature.endpoint_value
