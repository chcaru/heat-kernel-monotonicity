import PolarHeat
import Lean.Elab.Command

open Lean

/-- Require named proof dependencies to remain reachable from their entry
points. Stop at library boundaries so this only tests the project graph. -/
def checkPath (start : Name) (targets : List Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let mut todo := #[start]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    if !(`PolarHeat).isPrefixOf env.header.moduleNames[idx.toNat]! then continue
    let some info := env.checked.get.find? n | throwError "missing {n}"
    match info with
    | .thmInfo t => todo := todo ++ t.value.getUsedConstants
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | _ => pure ()
  for n in targets do
    if !seen.contains n then throwError "missing path {start} -> {n}"
    IO.println s!"verified dependency {start} -> {n}"

open PolarHeat

run_cmd checkPath ``flat_complete [``flat_late, ``flat_ray_rise, ``FlatLaw.classify, ``flat_canonical_failure]
run_cmd checkPath ``SymmetricInputs.classify [``MetricRoots.central, ``polar_analysis, ``CoordinateHeat.radial, ``off_pole,
   ``Spectrum.jet_decay, ``Spectrum.source_decay, ``Spectrum.source_joint,
   ``LaplaceData.path_estimates,
   ``LaplaceData.bridge, ``RegularSheets.diagonal, ``Bridge.lower_all, ``Bridge.midpoint_upper,
   ``Bridge.EquivariantPair.velocity, ``Bridge.near_joint, ``Bridge.moving_log, ``Bridge.middle_deriv, ``Background.necessary, ``PolarAnalysis.split,
   ``BlockTheory.result, ``Face.LocalModel.first, ``Face.LocalModel.second]
run_cmd checkPath ``BlockInputs.failure [``BlockTheory.failure, ``PolarAnalysis.late, ``Cartan.band,
   ``LaplaceData.bridge, ``Bridge.extend_joint]

run_cmd checkPath ``Riemann.HeatKernel.identify [``Riemann.ProbabilityVolume.unique,
   ``Riemann.Solution.unique, ``Riemann.laplacian_nonpos, ``Riemann.HeatKernel.vanishes]
run_cmd checkPath ``Riemann.HeatKernel.law [``Riemann.Solution.shift, ``Riemann.Solution.compare]
run_cmd checkPath ``Riemann.flat_metric [``flat_complete, ``Riemann.flat_geodesic, ``flat_ray_rise]
run_cmd checkPath ``Riemann.Torus.realization [``Riemann.Torus.atlas_exists, ``Riemann.Torus.Atlas.smooth_tensor, ``Riemann.Torus.Atlas.symmetries, ``Riemann.Torus.Atlas.lower, ``Riemann.Torus.Atlas.upper, ``Riemann.Torus.Atlas.lift_path, ``Riemann.Torus.Atlas.project_length]
run_cmd checkPath ``Riemann.Torus.quotient [``Riemann.Torus.Atlas.symmetric, ``Riemann.Torus.Atlas.classification, ``Riemann.Torus.Atlas.canonical_heat, ``Riemann.Torus.classical, ``Riemann.Torus.evolution, ``Riemann.Torus.volume_law, ``Riemann.Torus.injective_cell, ``Riemann.Torus.solution_formula, ``Riemann.HeatKernel.identify, ``Spectrum.heat_equation, ``Spectrum.average_profile, ``Walk.Uniform.closed_strip, ``Riemann.flat_metric, ``flat_ray_rise]
run_cmd checkPath ``Geometry.normal_exists [``Geometry.geodesic_family, ``Geometry.flow_exists, ``Geometry.post_smooth, ``Geometry.inverse_exists, ``Geometry.GeodesicFamily.invert, ``Geometry.spray_deriv, ``Geometry.Flow.tangents, ``Geometry.Flow.initial_derivative]
run_cmd checkPath ``Geometry.Normal.eikonal_bound [``Geometry.Normal.cost_deriv, ``Geometry.Normal.variation, ``Geometry.Positive.cauchy]
run_cmd checkPath ``Geometry.GeodesicFamily.boundary [``Geometry.GeodesicFamily.energy_variation, ``Geometry.GeodesicFamily.speed, ``Geometry.euler_lagrange, ``Geometry.conserved]
run_cmd checkPath ``Riemann.Change.pullback [``Riemann.Change.differential, ``Riemann.mixed_distance, ``Riemann.isometry_smooth, ``Riemann.distance_coordinates, ``Riemann.local_minimal, ``Riemann.normal_lower, ``Riemann.normal_upper, ``Geometry.normal_exists, ``Geometry.Normal.eikonal_bound, ``Geometry.GeodesicFamily.boundary]
run_cmd checkPath ``Riemann.Change.bijective [``Riemann.Change.left_inverse, ``Riemann.isometry_smooth]
run_cmd checkPath ``Riemann.torus_all [``Riemann.Torus.quotient, ``Riemann.ForHeat.transport, ``Riemann.Assertions.carry, ``Riemann.FixedRise.carry, ``Riemann.HeatKernel.map, ``Riemann.Solution.map, ``Riemann.Change.laplace, ``Riemann.ProbabilityVolume.map, ``Riemann.Change.pullback, ``Riemann.local_minimal, ``Riemann.flat_metric, ``flat_ray_rise]
run_cmd checkPath ``Riemann.Change.laplace [``Geometry.Pull.hessian, ``Geometry.Pull.transform, ``Geometry.Resolves.trace_eq, ``Riemann.trace_at, ``Riemann.Change.bijective]
run_cmd checkPath ``Riemann.ProbabilityVolume.map [``Riemann.Volume.raw_exists, ``Riemann.Volume.Raw.probability, ``Riemann.Volume.Raw.map, ``Riemann.Volume.Raw.local_mass, ``Riemann.Change.jacobian, ``Geometry.density_transform, ``Geometry.change_of_variables]
run_cmd checkPath ``Riemann.HeatKernel.invariant [``Riemann.HeatKernel.identify, ``Riemann.HeatKernel.map]
run_cmd checkPath ``Riemann.Symmetric.smooth_symmetries [``Riemann.Reflection.smooth, ``Riemann.Reflection.fixed, ``Riemann.Reflection.near_smooth, ``Riemann.Reflection.velocity, ``Riemann.smooth_by_distance, ``Riemann.Symmetric.reflections, ``Riemann.Reflection.opposite_radius, ``Riemann.Reflection.uniform, ``Riemann.Reflection.reverses, ``Riemann.Reflection.stationary, ``Riemann.short_unique, ``Riemann.Join.detect, ``Riemann.Join.radial, ``Riemann.segments, ``Riemann.Join.compactness, ``Riemann.Join.approximate, ``Riemann.local_minimal]
run_cmd checkPath ``Riemann.Symmetric.transitive [``Symmetries.midpoint, ``Riemann.Reflection.varies, ``Riemann.segments]
run_cmd checkPath ``Riemann.orthogonal_model [``Representation.finite_model, ``Representation.immersion_finite, ``Representation.local_capture, ``Representation.separates_deriv, ``Representation.stable_null, ``Representation.compact_moment, ``Representation.commutes, ``Representation.restrict_action, ``Riemann.Signal.small, ``Riemann.Signal.tangent, ``Riemann.Signal.immersion, ``Riemann.Signal.lift, ``Geometry.Parameter.Smooth.smooth, ``Riemann.Volume.probability_exists, ``Riemann.ProbabilityVolume.invariant, ``Riemann.ProbabilityVolume.support, ``Riemann.Change.pullback]
run_cmd checkPath ``Riemann.Symmetric.exponential [``Riemann.orthogonal_model, ``Riemann.Reflections.Exp_smooth, ``Riemann.Reflections.initial, ``Riemann.Reflections.geodesic, ``Riemann.Reflections.straight, ``Riemann.Reflections.shortest, ``Riemann.Reflections.minimizes, ``Riemann.Reflections.P_action, ``Riemann.Reflections.P_anti, ``Riemann.Reflections.P_mem, ``Representation.Full.arc, ``Representation.Full.compact, ``MatrixFlow.euler, ``Riemann.intrinsic_speed, ``Riemann.open_of_surjective]
run_cmd checkPath ``Riemann.Reflections.P_surj [``Riemann.Reflections.orbit_arc, ``Riemann.Reflections.S_natural]
run_cmd checkPath ``Representation.Full.bracket [``Representation.Full.conjugate, ``Representation.Full.tangent_mem, ``MatrixFlow.euler]
run_cmd checkPath ``Riemann.Reflections.pair [``Riemann.Change.differential, ``Riemann.Reflections.P_surj, ``Riemann.Reflections.stabilizer, ``Representation.Full.skew]
run_cmd checkPath ``SymmetricPair.frame [``SymmetricPair.parseval, ``SymmetricPair.projections, ``SymmetricPair.split_induction, ``SymmetricPair.resolves, ``SymmetricPair.joint_zero, ``SymmetricPair.jac_commute, ``SymmetricPair.jac_exchange, ``SymmetricPair.rho_symm, ``SymmetricPair.ad_skew, ``SymmetricPair.action_inner]
run_cmd checkPath ``SymmetricPair.simple [``SymmetricPair.represent, ``SymmetricPair.positive_direction, ``SymmetricPair.rank_one, ``SymmetricPair.jac_eigen_nonneg, ``SymmetricPair.trace_pos]
run_cmd checkPath ``SymmetricPair.root_finite [``SymmetricPair.orthogonal]
run_cmd checkPath ``Riemann.Reflections.radialMetric [``Riemann.Reflections.regular_open, ``Riemann.distance_error, ``Riemann.Reflections.orbit, ``Riemann.Reflections.jacobi, ``Riemann.Reflections.pair, ``Riemann.open_of_surjective, ``SymmetricPair.Orbit.rays, ``SymmetricPair.Orbit.overlap, ``SymmetricPair.Orbit.through, ``SymmetricPair.common_flat, ``SymmetricPair.align, ``SymmetricPair.regular, ``SymmetricPair.odd_transport, ``SymmetricPair.same_symmetry, ``SymmetricPair.polar]
run_cmd checkPath ``Riemann.Reflections.restricted [``Riemann.Reflections.geodesic, ``Riemann.Reflections.initial, ``Riemann.Reflections.transport, ``Riemann.Change.differential, ``SymmetricPair.d_point, ``SymmetricPair.jacobi_norm, ``SymmetricPair.d_root, ``SymmetricPair.d_commuting, ``SymmetricPair.generator_endpoint, ``SymmetricPair.transported_generator, ``MatrixFlow.plane]
run_cmd checkPath ``Riemann.Symmetric.metric_roots [``Riemann.Reflections.radialMetric, ``Riemann.Reflections.restricted, ``Riemann.Reflections.metricRoots, ``Riemann.Symmetric.model, ``Riemann.Symmetric.reflections, ``MetricRoots.central, ``MetricRoots.upper_period, ``MetricRoots.coroot_period, ``SymmetricPair.Orbit.rotation, ``SymmetricPair.reflects, ``SymmetricPair.rotation_return, ``SymmetricPair.fixes_wall, ``SymmetricPair.weyl, ``SymmetricPair.invariant, ``SymmetricPair.reflected_index, ``SymmetricPair.carries, ``SymmetricPair.jac_action, ``SymmetricPair.flat_through, ``SymmetricPair.root_finite, ``SymmetricPair.Orbit.complete_chart]
run_cmd checkPath ``Riemann.Symmetric.spectral [``Riemann.Symmetric.law, ``Riemann.ProbabilityVolume.map, ``Riemann.orthogonal_model, ``Riemann.Change.laplace, ``Riemann.Modes.dense, ``Riemann.Modes.separates, ``Riemann.Modes.coefficients, ``Riemann.Modes.Law.span, ``Riemann.Modes.Law.restrict, ``Riemann.Modes.System.laplace, ``Riemann.Modes.System.restrict, ``Riemann.Modes.System.gram, ``Riemann.Modes.system_exists]
run_cmd checkPath ``Riemann.Modes.Law.pointwise [``Riemann.laplacian_square, ``Riemann.laplacian_nonpos, ``Riemann.Modes.Law.rayleigh, ``Riemann.Modes.Law.below, ``Riemann.Modes.Law.orthogonal, ``Riemann.Modes.Law.green, ``Riemann.Modes.diagonal]
run_cmd checkPath ``Riemann.Symmetric.spatial [``Riemann.Symmetric.exponential, ``Riemann.Symmetric.slope, ``Riemann.energy_norm]
run_cmd checkPath ``Riemann.Modes.decompose [``Riemann.Modes.counting, ``Riemann.Modes.finite_cutoff, ``Riemann.Modes.rank_bound, ``Riemann.Modes.ball_bound, ``Riemann.Modes.Law.pointwise, ``Riemann.Modes.Counting.level, ``Riemann.ProbabilityVolume.lower, ``Riemann.Symmetric.spatial]
run_cmd checkPath ``Riemann.Modes.Decomposition.strip [``Riemann.Modes.Decomposition.functional, ``Riemann.Modes.Decomposition.contract, ``Riemann.Modes.Decomposition.finite_solution, ``Riemann.Modes.Decomposition.single, ``Riemann.Modes.Decomposition.action_sum, ``Riemann.Modes.Decomposition.heat_sum, ``Riemann.Modes.Decomposition.trace, ``Riemann.Modes.Counting.increasing, ``Riemann.Modes.moments, ``Riemann.Modes.absorb, ``Riemann.Modes.Law.dense, ``Riemann.Solution.compare]
run_cmd checkPath ``Riemann.Symmetric.kernel [``Riemann.Modes.decompose, ``Riemann.Modes.Decomposition.solves, ``Riemann.Modes.Decomposition.spatial, ``Riemann.Modes.Decomposition.series, ``Riemann.Modes.Decomposition.damped_sum, ``Riemann.Modes.Decomposition.distances, ``Riemann.Modes.Decomposition.time_derivative, ``Riemann.Modes.Decomposition.strip, ``Riemann.HeatKernel.identify, ``Riemann.Volume.probability_exists, ``Riemann.jet_sum, ``Riemann.laplacian_series, ``Riemann.Reflections.Patch.second_bound, ``Riemann.Reflections.stable_deriv, ``Riemann.Reflections.patch_exists, ``Riemann.Reflections.two_first, ``Riemann.Reflections.displacement, ``Riemann.Reflections.radialMetric]
run_cmd checkPath ``Riemann.Symmetric.fundamental [``Riemann.Modes.Decomposition.markov, ``Riemann.Modes.Decomposition.analytic, ``Riemann.HeatKernel.unique, ``Riemann.HeatKernel.nonneg, ``Riemann.HeatKernel.law, ``Riemann.HeatKernel.strict_positive, ``Riemann.HeatKernel.diag_pos, ``HeatSeries.analytic]
run_cmd checkPath ``Riemann.Symmetric.laplaceData [``Riemann.Symmetric.fundamental, ``Riemann.Symmetric.complex_slope, ``Riemann.Modes.Law.dirichlet, ``Riemann.Modes.Decomposition.resolution_of, ``Riemann.Modes.Decomposition.dirichlet, ``Riemann.Modes.Decomposition.norm_int, ``Riemann.Modes.Decomposition.gram, ``Riemann.Modes.Decomposition.classical]
run_cmd checkPath ``Riemann.LocalTrial.uniform [``Riemann.Trial.power, ``Riemann.Trial.sandwich, ``Riemann.Trial.duhamel, ``Riemann.Forced.duhamel, ``Riemann.Forced.step, ``Riemann.Forced.nonpos, ``Riemann.Concentrates.initial, ``Riemann.Concentrates.test, ``Riemann.HeatKernel.trial, ``Riemann.HeatKernel.shifted, ``Riemann.HeatKernel.mean_action, ``Riemann.Trial.mass_limit, ``Riemann.Trial.positive_mass, ``Riemann.LocalTrial.comparison, ``Riemann.LocalTrial.limit, ``Riemann.LocalTrial.bound_at, ``Riemann.LocalTrial.initial, ``Riemann.Capped.double, ``Riemann.Capped.global, ``Riemann.cap_triangle, ``Riemann.HeatKernel.invariant]
run_cmd checkPath ``Geometry.Normalized.cutoff_equation [``Geometry.Normalized.kernel_equation, ``Geometry.Normalized.residual, ``Geometry.Normalized.recurrence, ``Geometry.Normalized.principal_equation, ``Geometry.Normalized.step, ``Geometry.radialPrimitive_equation, ``Geometry.moment_equation, ``Geometry.moment_smooth, ``Geometry.moment_derivative, ``Geometry.moment_gradient, ``Geometry.post_smooth, ``Geometry.excess_zero, ``Geometry.Resolves.delta, ``Geometry.delta_leader, ``Geometry.kernel_cross, ``Geometry.phase_energy, ``Geometry.heatPhase_grad, ``Geometry.delta_prod, ``Geometry.delta_exp, ``Geometry.delta_smul, ``Geometry.delta_add, ``Geometry.delta_smooth]
run_cmd checkPath ``Riemann.Symmetric.gaussian [``Riemann.Window.trial, ``Riemann.Window.equation, ``Riemann.Window.laplace, ``Riemann.Window.continuous, ``Riemann.Parameters.Regular.trace, ``Riemann.Parameters.Regular.local_inverse, ``Riemann.Parameters.induced_local, ``Riemann.Parameters.around, ``Riemann.Reflections.induced_origin, ``Riemann.Reflections.gauss, ``Riemann.Reflections.window, ``Riemann.Reflections.trials, ``Riemann.Reflections.transport, ``Riemann.LocalTrial.uniform, ``Riemann.induced_smooth, ``Geometry.normalize, ``Geometry.Truncation.size, ``Geometry.Truncation.dominates, ``Geometry.Truncation.annulus, ``Geometry.Truncation.residual_bounds, ``Geometry.Normalized.cutoff_equation, ``Geometry.Pull.trace, ``SymmetricPair.d_point, ``SymmetricPair.flat_component]
run_cmd checkPath ``Riemann.Window.differentiate [``Riemann.Residual.derivative, ``Riemann.Fades.quotient, ``Riemann.Residual.move, ``Riemann.Motion.slope_eq, ``Riemann.Motion.field_smooth, ``Riemann.Window.motion, ``Geometry.ErrorForm.step, ``Geometry.amplitude_smooth, ``Geometry.leader_slope, ``Geometry.ErrorForm.fades]
run_cmd checkPath ``Riemann.Window.relative [``Riemann.Residual.control, ``Riemann.Residual.power, ``Riemann.Controlled.add, ``Riemann.Window.trial, ``Riemann.LocalTrial.initial, ``Geometry.ErrorForm.dominates, ``Geometry.amplitude_main, ``Geometry.amplitude_far, ``Geometry.relative_error]
run_cmd checkPath ``Riemann.Symmetric.canonical_iff [``Riemann.Symmetric.kernel, ``Riemann.Symmetric.resolved, ``Riemann.Symmetric.estimates, ``Riemann.Symmetric.gaussian, ``Riemann.LogControl.estimates, ``Riemann.LogControl.quadratic, ``Riemann.Reflections.logControl, ``Riemann.Reflections.expansion, ``Riemann.PlaneExpansion.logarithmic, ``Riemann.PlaneExpansion.log_limit, ``Riemann.PlaneExpansion.hessian, ``Riemann.JetError.scaled_mixed, ``Riemann.Window.expansion, ``Riemann.Window.jets, ``Riemann.Window.relative, ``Riemann.Window.mixed, ``Riemann.Window.first, ``Riemann.Window.differentiate, ``Riemann.Reflections.plane, ``Riemann.HeatKernel.replace_kernel, ``LaplaceData.canonical, ``Walk.Heat.unique]
run_cmd checkPath ``Riemann.Symmetric.polar [``Riemann.Reflections.polar_data, ``Riemann.Reflections.radial_heat, ``Riemann.Reflections.radial_laplacian, ``Riemann.LogControl.near, ``Riemann.Symmetric.resolved, ``Riemann.Reflections.metricRoots, ``Riemann.Window.center_trace, ``Riemann.Twice.extend, ``Geometry.Normalized.first_zero, ``SymmetricPair.trace_family, ``SymmetricPair.Orbit.Invariant.radial_trace, ``SymmetricPair.Orbit.Invariant.vertical, ``SymmetricPair.Orbit.Invariant.angular, ``SymmetricPair.angular_velocity, ``SymmetricPair.Orbit.centered_second, ``SymmetricPair.transported_generator, ``SymmetricPair.rotation_return]
run_cmd checkPath ``Riemann.Symmetric.polar_order [``Riemann.Symmetric.polar, ``Cartan.positive, ``PDE.PositiveForm.order, ``PolarAnalysis.late, ``Riemann.Symmetric.fixed, ``Riemann.Symmetric.track, ``Riemann.Reflections.straight]
run_cmd checkPath ``Riemann.Symmetric.rising_interval [``Riemann.Symmetric.track]
run_cmd checkPath ``Riemann.Reflections.bridge [``LaplaceData.spatial_bridge, ``Bridge.lower_all, ``Bridge.near_joint, ``Riemann.LogControl.speed, ``Riemann.Reflections.logControl, ``Riemann.Symmetric.gaussian, ``Riemann.Symmetric.resolved]
run_cmd checkPath ``Riemann.Reflections.off_expansion [``Riemann.Reflections.cell_window, ``Riemann.Reflections.unbroken, ``Riemann.Window.off_expansion, ``Riemann.Window.off_jets, ``Riemann.Window.off_control, ``Riemann.Window.detour, ``Riemann.Residual.derivative, ``Riemann.Window.penalty, ``Riemann.Symmetric.gaussian, ``Riemann.Residual.power]
run_cmd checkPath ``Riemann.Reflections.cell_window [``Riemann.Reflections.cell_lift, ``Riemann.Reflections.jacobi, ``CentralForm.nonfocal, ``Riemann.Sole.near, ``Symmetries.same_arc, ``Geometry.normalize_on]
run_cmd checkPath ``Riemann.Symmetric.sheets [``Riemann.Reflections.sheet_analysis, ``Riemann.Reflections.regular_sheets, ``Riemann.Reflections.bridge, ``Riemann.Reflections.off_expansion, ``Riemann.ExpansionAt.off_cut, ``Riemann.Reflections.principal_slope, ``Riemann.AtJets.scaled_mixed, ``LaplaceData.sheets, ``BridgeInput.estimates]
run_cmd checkPath ``Riemann.Reflections.principal_germ [``Geometry.Normalized.amplitude, ``Riemann.Reflections.excess_formula, ``Riemann.Reflections.metric_inner, ``Geometry.Normalized.trace_excess, ``Geometry.Normalized.sinc_cov]
