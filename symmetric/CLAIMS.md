# Paper 03 from page to proof

The first table follows the [v2.0 preprint](paper/classification.pdf). The links in the last column open the Lean statements. The tables below index the other theorems in the same [file](lean/ClassificationStatement.lean). Together they cover all 196 names checked by the reader audit.

For the assumptions, read [the statement guide](STATEMENTS.md). For the derivations, use the [proof map](MANIFOLD.md) and search the first column of [reader-routes.tsv](verify/reader-routes.tsv) for a theorem name. The [separate type checks](verify/ReviewClaims.lean) spell out the complete types of the three main entry points. The [geometry checks](verify/ReviewModels.lean) expand the root data in Table 1, the product and quotient definitions, the off-cut coefficient and the three-plane normalization.

For applications of Theorems 1.1–1.3 and 12.1, see [two worked examples](verify/ReviewApplications.lean). These use the ordinary Riemannian volume convention. They are separate from the reader inventory.

## Numbered results

The conclusions for Theorems 1.2 and 12.1 are included in both formulations of Theorem 1.1. The links in their own rows give additional forms and consequences. In §§8–10 the paper assumes an unbounded sequence of good times for the necessity arguments. Several formal results there use only infinitely many distinct good times.

| Result and PDF page | Scope to check | Lean statements |
| --- | --- | --- |
| [Theorem 1.1](paper/classification.pdf#page=2), p. 2 | The four conditions hold equivalently at every pole. The fourth uses an injective sequence of positive times. The list is a Riemannian product, including the empty product. | [`from_roots`](lean/ClassificationStatement.lean#L60) · [`from_volume`](lean/ClassificationStatement.lean#L105) |
| [Theorem 1.2](paper/classification.pdf#page=2), p. 2 | On every irreducible compact-type space use the table clause of Theorem 1.1. The table works for every admissible flat and root description. When the entry fails, the geodesic is chosen before the time threshold. | [`point_irreducible`](lean/ClassificationStatement.lean#L674) · [`given_table`](lean/ClassificationStatement.lean#L3197) · [`given_rise`](lean/ClassificationStatement.lean#L3184) |
| [Theorem 1.3](paper/classification.pdf#page=2), p. 2 | The input can be any full discrete lattice. The quotient and kernel are constructed. A single geodesic suffices at all late times off the list. | [`from_lattice`](lean/ClassificationStatement.lean#L197) · [`orthogonal_sum`](lean/ClassificationStatement.lean#L3409) · [`coordinate_torus`](lean/ClassificationStatement.lean#L3426) |
| [Lemma 2.1](paper/classification.pdf#page=4), p. 4 | The [invariant operator](lean/PolarHeat/OperatorFormula.lean#L34) has the stated spectrum with multiplicities. The [eigenpolynomials](lean/PolarHeat/PolarPolynomialBasis.lean#L29) have nonnegative lower coefficients. For the first layer, the factor is positive and a spatial constant is allowed. | [`spectrum`](lean/ClassificationStatement.lean#L1090) · [`spectral_formula`](lean/ClassificationStatement.lean#L1103) |
| [Lemma 2.2](paper/classification.pdf#page=5), p. 5 | A fixed finite linear combination of derivatives has an eventual strict sign unless identically zero. A finite positive accumulation point uses a punctured neighborhood. The tests allow derivatives at both endpoints and disconnected compact manifolds. | [`component_tests`](lean/ClassificationStatement.lean#L398) · [`rigidity`](lean/ClassificationStatement.lean#L3541) |
| [Lemma 3.1](paper/classification.pdf#page=5), p. 5 | The [hypotheses on the simplex](lean/PolarHeat/SimplexComparison.lean#L31) give weak coordinate inequalities and strict geodesic inequalities. | [`simplex`](lean/ClassificationStatement.lean#L1166) |
| [Lemma 7.1](paper/classification.pdf#page=11), p. 11 | All three angles must be acute. Exactly the three vertices are nearest in the full lattice, and the center lies in their affine plane. The conclusion is equality of their three side lengths. | [`acute_triangle`](lean/ClassificationStatement.lean#L1601) |
| [Lemma 7.2](paper/classification.pdf#page=11), p. 11 | For a nonzero lattice the [shortest shell exists](lean/PolarHeat/Minimum.lean#L27) and generates an orthogonal summand. The proof gives the ADE decomposition at a common scale, integral pairings and reflection invariance. Dimension zero uses the [empty sum](lean/PolarHeat/ADEDecomposition.lean#L21). | [`shortest_summand`](lean/ClassificationStatement.lean#L1618) |
| [Lemma 8.1](paper/classification.pdf#page=14), p. 14 | At the midpoint, equality of all active curvature scalars includes the flat value zero. The mixed-Hessian identity is also available separately. | [`midpoint_scalars`](lean/ClassificationStatement.lean#L1743) · [`midpoint_hessian`](lean/ClassificationStatement.lean#L1756) |
| [Corollary 8.2](paper/classification.pdf#page=14), p. 14 | The flat factor splits with the actual pure periods. The proof starts with an infinite set of good times and allows coupled quotients. | [`flat_product`](lean/ClassificationStatement.lean#L1926) · [`separation`](lean/ClassificationStatement.lean#L988) |
| [Lemma 9.1](paper/classification.pdf#page=14), p. 14 | The second and third clauses of the component tests listed under Lemma 2.2 give the two conclusions with the extended path distance. For the logarithmic derivative the pair must be at finite distance. Distinct minimizing paths are counted on the closed interval. | [`compact_tests`](lean/ClassificationStatement.lean#L224) · [`cut_derivative`](lean/ClassificationStatement.lean#L3550) · [`cut_many`](lean/ClassificationStatement.lean#L3558) |
| [Proposition 9.2](paper/classification.pdf#page=15), p. 15 | Every period is generated by periods in individual factors and the allowed pair translations. This concerns the group of periods before decomposing the sphere blocks. | [`singles`](lean/ClassificationStatement.lean#L2014) |
| [Corollary 10.1](paper/classification.pdf#page=17), p. 17 | The kernel is intrinsic to the maximal flat. The proof covers the embedded flat through every maximal tangent flat. The spin examples give the converse failure in the paper. A pair of spheres gives another counterexample. | [`maximal_flats`](lean/ClassificationStatement.lean#L799) · [`embedded_order`](lean/ClassificationStatement.lean#L831) · [`spin_examples`](lean/ClassificationStatement.lean#L2690) · [`flat_converse`](lean/ClassificationStatement.lean#L849) |
| [Lemma 11.1](paper/classification.pdf#page=18), p. 18 | One positive constant works along the line. A single interval and time threshold give both error bounds of order t². The limit in (14) exists and gives the derivative of the same first correction. | [`from_face`](lean/ClassificationStatement.lean#L258) · [`positive_face`](lean/ClassificationStatement.lean#L3218) |
| [Theorem 12.1](paper/classification.pdf#page=20), p. 20 | The finiteness clause of Theorem 1.1 applies to every excluded space. At each bad time some minimizing segment has an open subinterval of increase. For this last assertion the segment can depend on time. | [`bad_time`](lean/ClassificationStatement.lean#L445) · [`fixed_derivatives`](lean/ClassificationStatement.lean#L3304) |
| [Lemma A.1](paper/classification.pdf#page=22), p. 22 | For each root length separately, the [log Hessian](lean/PolarHeat/AngularSigns.lean#L24) is negative semidefinite with nonnegative mixed entries. The angular-coordinate version includes the factor of four. | [`mix_two`](lean/ClassificationStatement.lean#L1181) · [`mix_four`](lean/ClassificationStatement.lean#L1188) |

The finite calculations in the [verification guide](VERIFY.md) are separate from these results. The tables link mathematical statements and alternative proof routes. A row need not use the same intermediate argument as the prose.

## Foundations and conventions

| Topic | Lean statements |
| --- | --- |
| Heat from a point source, existence and uniqueness | [`point_uniqueness`](lean/ClassificationStatement.lean#L650) · [`point_equivalence`](lean/ClassificationStatement.lean#L643) · [`heat_equation`](lean/ClassificationStatement.lean#L578) |
| Probability volume and ordinary volume on compact manifolds | [`compact_kernel`](lean/ClassificationStatement.lean#L210) · [`component_kernel`](lean/ClassificationStatement.lean#L381) · [`ordinary_kernel`](lean/ClassificationStatement.lean#L425) |
| Levi-Civita connection, curvature and higher derivatives | [`levi_civita`](lean/ClassificationStatement.lean#L570) · [`curvature_operator`](lean/ClassificationStatement.lean#L591) · [`higher_derivatives`](lean/ClassificationStatement.lean#L604) |
| Geodesic equation and minimization against all continuously differentiable competitors | [`geodesic_equation`](lean/ClassificationStatement.lean#L3483) · [`minimizing`](lean/ClassificationStatement.lean#L3490) |
| Global symmetries, smooth splitting and irreducibility | [`symmetry_test`](lean/ClassificationStatement.lean#L706) · [`tensor_splitting`](lean/ClassificationStatement.lean#L716) · [`smooth_irreducible`](lean/ClassificationStatement.lean#L719) · [`irreducible`](lean/ClassificationStatement.lean#L1050) |
| Scales, choice of pole and realization of every positive scale | [`scaling`](lean/ClassificationStatement.lean#L2766) · [`all_scales`](lean/ClassificationStatement.lean#L3324) · [`prescribed_pole`](lean/ClassificationStatement.lean#L2783) |
| Metric approximation by Gaussian steps and the classical kernel | [`Gaussian_normalization`](lean/ClassificationStatement.lean#L2805) · [`walk`](lean/ClassificationStatement.lean#L894) · [`heat`](lean/ClassificationStatement.lean#L880) |

## Geometry and eigenfunctions · §2

| Topic | Lean statements |
| --- | --- |
| Construction of polar data and restriction to a flat | [`polar`](lean/ClassificationStatement.lean#L866) · [`restriction`](lean/ClassificationStatement.lean#L1119) |
| Central forms, closed alcoves, period lifts and fundamental group | [`quotients`](lean/ClassificationStatement.lean#L1150) · [`alcove`](lean/ClassificationStatement.lean#L1134) · [`period_sheets`](lean/ClassificationStatement.lean#L543) |
| Coroot periods and the general marked table | [`coroot`](lean/ClassificationStatement.lean#L960) · [`cartan`](lean/ClassificationStatement.lean#L1073) · [`restricted`](lean/ClassificationStatement.lean#L903) |

## Monotonicity · §3 and Appendix A

| Topic | Lean statements |
| --- | --- |
| Entire continuation on a geodesic, peak at the pole and action of extra symmetries | [`orbits`](lean/ClassificationStatement.lean#L1208) · [`extra`](lean/ClassificationStatement.lean#L1227) · [`enlarged`](lean/ClassificationStatement.lean#L2978) |
| Boundary terms and evolution of the integrated positive gradient | [`wall_terms`](lean/ClassificationStatement.lean#L2834) · [`energy_identity`](lean/ClassificationStatement.lean#L2850) · [`pole_energy`](lean/ClassificationStatement.lean#L2863) |
| Radial initial data and the limit at a pole | [`decreasing_data`](lean/ClassificationStatement.lean#L2890) · [`point_limit`](lean/ClassificationStatement.lean#L2900) · [`by_energy`](lean/ClassificationStatement.lean#L2910) |
| The rank-two and rank-four root lists and ordered coordinates | [`hex_forms`](lean/ClassificationStatement.lean#L2927) · [`four_forms`](lean/ClassificationStatement.lean#L2941) · [`four_ordered`](lean/ClassificationStatement.lean#L2950) |
| Rotation in rank two, sign coordinates and triality | [`eighth_turn`](lean/ClassificationStatement.lean#L2999) · [`half_signs`](lean/ClassificationStatement.lean#L3017) · [`triality`](lean/ClassificationStatement.lean#L3033) |

## Irreducible tests · §§4–6

| Topic | Lean statements |
| --- | --- |
| Cyclic degrees, first frequencies and leading layers | [`cyclic`](lean/ClassificationStatement.lean#L1242) · [`cyclic_modes`](lean/ClassificationStatement.lean#L1256) · [`cyclic_terms`](lean/ClassificationStatement.lean#L1283) |
| Type A torus term and tests on the quotient | [`cyclic_flat`](lean/ClassificationStatement.lean#L1298) · [`cyclic_tests`](lean/ClassificationStatement.lean#L1315) |
| Signed forms, leading layers and the even lattice | [`signed_forms`](lean/ClassificationStatement.lean#L1336) · [`signed_terms`](lean/ClassificationStatement.lean#L1358) · [`even_flat`](lean/ClassificationStatement.lean#L1375) |
| The two minimizing lifts, explicit tests and the next layer | [`signed_gradient`](lean/ClassificationStatement.lean#L1390) · [`signed_tests`](lean/ClassificationStatement.lean#L1416) · [`signed_four`](lean/ClassificationStatement.lean#L1455) |
| Three-planes in ℝ⁹, the spectral tie and the two weights | [`signed_tie`](lean/ClassificationStatement.lean#L1428) · [`grassmann_moments`](lean/ClassificationStatement.lean#L1488) · [`grassmann_flat`](lean/ClassificationStatement.lean#L1500) · [`tie_example`](lean/ClassificationStatement.lean#L3275) |
| Admissible B₃ multiplicities and geometric models | [`B_choices`](lean/ClassificationStatement.lean#L2614) · [`oriented_grassmann`](lean/ClassificationStatement.lean#L2646) · [`double_group`](lean/ClassificationStatement.lean#L2675) |
| E₆, E₇ and E₈, including the central forms | [`exceptional_tests`](lean/ClassificationStatement.lean#L1526) · [`exceptional_orbits`](lean/ClassificationStatement.lean#L1530) · [`exceptional_point`](lean/ClassificationStatement.lean#L1548) |
| Examples of global forms in the text | [`even_forms`](lean/ClassificationStatement.lean#L2715) · [`projective`](lean/ClassificationStatement.lean#L2723) · [`exceptional_examples`](lean/ClassificationStatement.lean#L2738) |

## Tori and coupling · §§7–9

| Topic | Lean statements |
| --- | --- |
| Lifted Gaussian, gradient, directional zeros and the obstruction from a triangle | [`torus_pull`](lean/ClassificationStatement.lean#L1580) · [`torus_gradient`](lean/ClassificationStatement.lean#L1585) · [`torus_slope`](lean/ClassificationStatement.lean#L1591) · [`acute_rise`](lean/ClassificationStatement.lean#L1608) |
| Universal Riemannian product, including any given universal cover | [`de_rham`](lean/ClassificationStatement.lean#L3445) · [`given_universal`](lean/ClassificationStatement.lean#L3456) · [`universal_product`](lean/ClassificationStatement.lean#L1883) |
| Deck maps, Clifford translations and the compact product cover | [`deck_actions`](lean/ClassificationStatement.lean#L3066) · [`clifford`](lean/ClassificationStatement.lean#L3053) · [`compact_product`](lean/ClassificationStatement.lean#L1856) |
| Polynomial growth and decay away from the diagonal across all components | [`component_growth`](lean/ClassificationStatement.lean#L469) · [`component_distant`](lean/ClassificationStatement.lean#L483) |
| Coordinates, covariant tensors and arbitrary orthonormal frames | [`distant_chart`](lean/ClassificationStatement.lean#L1643) · [`distant`](lean/ClassificationStatement.lean#L1668) · [`distant_frame`](lean/ClassificationStatement.lean#L1675) |
| Weight in a sum over sheets, including the criterion for a plain average | [`component_cover`](lean/ClassificationStatement.lean#L506) · [`finite_cover`](lean/ClassificationStatement.lean#L1717) |
| Regular branches and the mixed derivative at the midpoint | [`off_cut`](lean/ClassificationStatement.lean#L1782) · [`branch_rate`](lean/ClassificationStatement.lean#L1798) · [`mixed_rate`](lean/ClassificationStatement.lean#L1831) |
| Root rotations and infinitely many minimizing paths on a wall | [`root_rotations`](lean/ClassificationStatement.lean#L3102) · [`wall_multiplicity`](lean/ClassificationStatement.lean#L3123) |
| A cut for coupled periods, the limiting log derivative and the two radii | [`coupled_cut`](lean/ClassificationStatement.lean#L2001) · [`cut_rate`](lean/ClassificationStatement.lean#L1958) · [`cut_slopes`](lean/ClassificationStatement.lean#L1967) |

## Spheres and flats · §10

| Topic | Lean statements |
| --- | --- |
| Pair translations, the graph and the criterion on a connected block | [`sphere_graph`](lean/ClassificationStatement.lean#L2038) · [`sphere_component`](lean/ClassificationStatement.lean#L2190) |
| Harmonic polynomials and the addition formula | [`spherical_harmonics`](lean/ClassificationStatement.lean#L3141) · [`addition_formula`](lean/ClassificationStatement.lean#L3148) |
| Projection weights, layers and the obstruction on larger blocks | [`sphere_spectrum`](lean/ClassificationStatement.lean#L2074) · [`sphere_terms`](lean/ClassificationStatement.lean#L2115) · [`sphere_failure`](lean/ClassificationStatement.lean#L2136) |
| Two equal spheres and the similarity between D₄ and its dual | [`sphere_pair`](lean/ClassificationStatement.lean#L2159) · [`four_similarity`](lean/ClassificationStatement.lean#L2199) |
| Maximal flats as images and immersions | [`flat_immersion`](lean/ClassificationStatement.lean#L815) · [`maximal_images`](lean/ClassificationStatement.lean#L822) |

## Short times and finite exceptions · §§11–12

| Topic | Lean statements |
| --- | --- |
| Uniform logarithmic estimates and differentiated expansion off the cut | [`component_log`](lean/ClassificationStatement.lean#L457) · [`varadhan`](lean/ClassificationStatement.lean#L2240) · [`interior`](lean/ClassificationStatement.lean#L922) · [`off_coefficient`](lean/ClassificationStatement.lean#L2224) |
| The face formula in a chosen presentation and the two-term expansion | [`stratum`](lean/ClassificationStatement.lean#L943) · [`face_expansion`](lean/ClassificationStatement.lean#L2245) |
| Local integral, covariance and trace term in the calculation of the first coefficient | [`whole_face`](lean/ClassificationStatement.lean#L2323) · [`face_covariance`](lean/ClassificationStatement.lean#L2288) · [`face_trace`](lean/ClassificationStatement.lean#L2262) |
| Leading slope and rational parts on the classical and exceptional edges | [`first_amplitude`](lean/ClassificationStatement.lean#L2366) · [`cyclic_short`](lean/ClassificationStatement.lean#L2417) · [`signed_short`](lean/ClassificationStatement.lean#L2429) · [`exceptional_short`](lean/ClassificationStatement.lean#L2442) · [`exceptional_rational`](lean/ClassificationStatement.lean#L2456) |
| Transport identity, correction and limit at the cancellation in ℝ⁸ | [`from_cancellation`](lean/ClassificationStatement.lean#L310) · [`transport_ratios`](lean/ClassificationStatement.lean#L3355) · [`cancellation`](lean/ClassificationStatement.lean#L2380) |
| Oriented three-planes and the realization of the scale in the paper | [`oriented_spaces`](lean/ClassificationStatement.lean#L3246) · [`oriented_scale`](lean/ClassificationStatement.lean#L3332) · [`oriented_unit`](lean/ClassificationStatement.lean#L338) · [`oriented_profile`](lean/ClassificationStatement.lean#L3250) |
| The derivative on an actual curve of frames and the normalized limit | [`oriented_limit`](lean/ClassificationStatement.lean#L353) · [`normalized_slope`](lean/ClassificationStatement.lean#L3339) · [`cancellation_example`](lean/ClassificationStatement.lean#L3257) |
| A single central quotient and the three parts of the table of lengths | [`central_cut`](lean/ClassificationStatement.lean#L2478) · [`cyclic_row`](lean/ClassificationStatement.lean#L2497) · [`signed_rows`](lean/ClassificationStatement.lean#L2507) · [`exceptional_rows`](lean/ClassificationStatement.lean#L2520) |
| Minimum on a central sheet and logarithmic derivatives at equal-distance lifts | [`central_minimum`](lean/ClassificationStatement.lean#L2619) · [`contact_logs`](lean/ClassificationStatement.lean#L2548) |
| Type A with the full weight lattice, including [an inactive sheet with tied lifts](lean/PolarHeat/CyclicInactiveSheet.lean#L26) | [`weight_triangle`](lean/ClassificationStatement.lean#L2559) |
| Limit on an equal-sphere edge | [`sphere_edge_limit`](lean/ClassificationStatement.lean#L2576) |

## Equivalent formulations and intermediate reductions

| Topic | Lean statements |
| --- | --- |
| Tensor and curvature versions of the classification | [`from_tensor`](lean/ClassificationStatement.lean#L178) · [`from_curvature`](lean/ClassificationStatement.lean#L151) |
| At a prescribed pole and for the kernel on the whole manifold | [`point_classification`](lean/ClassificationStatement.lean#L659) · [`given_source`](lean/ClassificationStatement.lean#L3169) · [`manifold`](lean/ClassificationStatement.lean#L756) · [`classical`](lean/ClassificationStatement.lean#L761) |
| Global and irreducible versions via the standard cover criterion | [`standard_classification`](lean/ClassificationStatement.lean#L724) · [`standard_irreducible`](lean/ClassificationStatement.lean#L736) |
| Tori in the metric, classical and fixed-source formulations | [`torus`](lean/ClassificationStatement.lean#L31) · [`torus_classical`](lean/ClassificationStatement.lean#L42) · [`standard_torus`](lean/ClassificationStatement.lean#L695) · [`point_torus`](lean/ClassificationStatement.lean#L630) · [`given_torus`](lean/ClassificationStatement.lean#L3193) |
| The formulation using least length | [`least_torus`](lean/ClassificationStatement.lean#L3498) · [`least_classification`](lean/ClassificationStatement.lean#L3509) · [`least_irreducible`](lean/ClassificationStatement.lean#L3514) |
| Riemannian product criterion, factorization and sufficiency | [`product_criterion`](lean/ClassificationStatement.lean#L3391) · [`product`](lean/ClassificationStatement.lean#L1008) · [`smooth_products`](lean/ClassificationStatement.lean#L3419) · [`positive`](lean/ClassificationStatement.lean#L976) |
| Passage to a universal cover and intermediate reductions using Cartan data | [`universal`](lean/ClassificationStatement.lean#L1025) · [`blocks`](lean/ClassificationStatement.lean#L1039) · [`reduction`](lean/ClassificationStatement.lean#L1061) |
| Canonical metric kernels on symmetric spaces | [`general`](lean/ClassificationStatement.lean#L770) · [`excluded`](lean/ClassificationStatement.lean#L787) |
| The older conditional reductions retained for comparison | [`general_conditional`](lean/ClassificationStatement.lean#L3570) · [`excluded_conditional`](lean/ClassificationStatement.lean#L3575) |
