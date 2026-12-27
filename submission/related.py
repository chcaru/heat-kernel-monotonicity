"""Editorial groups and plain-text mathematics for the additional papers.

Each entry gives a filename stem, the proposed account of AI work and a
specific question for a reader. The seven lead papers have their own forms.
"""
EXTRA = {
    "a,b>0": "a, b > 0", "a,b\\ge1": "a, b ≥ 1", "e^{-sV}": "exp(−sV)", "s": "s",
    "b=1": "b = 1", "b\\ge2": "b ≥ 2", "a+b=n": "a + b = n", "n+1": "n + 1",
    "jk": "jk", "j,k": "j, k", "nt": "nt", "1/t": "1/t", "1/n": "1/n",
    "\\log n+s": "log n + s", "O((\\log n)/n)": "O((log n)/n)", "L^p": "Lᵖ",
    "O((\\log n)^2/n^2)": "O((log n)²/n²)", "2\\log n+s": "2 log n + s",
    "\\mathrm{SU}(n)": "SU(n)", "\\mathrm{SU}(3)": "SU(3)", "\\SU(3)": "SU(3)",
    "0\\le x\\le1": "0 ≤ x ≤ 1", "-1": "−1", "A_2": "A₂", "-1/2": "−1/2",
    "\\epsilon>0": "ε > 0", "e^{2\\pi i k/n}I": "exp(2πik/n) I",
    "1\\le k\\le\\epsilon n": "1 ≤ k ≤ εn", "2\\pi^2 k/n^2": "2π²k/n²",
    "k=o(n)": "k = o(n)", "c_0\\sqrt n": "c₀√n", "n-1": "n − 1", "n": "n",
    "2\\pi^2/((n-1)t)\\ge4+\\eps": "2π²/((n − 1)t) ≥ 4 + ε",
    "1-\\exp(-2\\sqrt{\\lambda})": "1 − exp(−2√λ)",
    "UV": "UV", "U": "U", "[0,1]": "[0, 1]", "V": "V", "R": "R", "nR": "nR",
    "2T": "2T", "-\\pi^2 k(n-k)": "−π²k(n − k)",
    "G_2": "G₂", "F_4": "F₄", "n=1,2,4": "n = 1, 2, 4", "L_1": "L₁",
    "(n-1/n)t\\ge4\\log n+9": "(n − 1/n)t ≥ 4 log n + 9",
    "4\\le n\\le12": "4 ≤ n ≤ 12", "c(\\log n)^{1/4}": "c(log n)^(1/4)",
}

# The third column is for author review only. It is absent from the form.
RELATED = {
    "Heat and bridges": [
        ("time-concavity", "Developed the bridge comparisons and shift estimates, including "
         "the revised proof at the cut locus.",
         "Use the corrected two-scale argument in §§4–5. The full cut power uses the "
         "stated larger shift when c > h. Check the conditioning at singular endpoints."),
        ("bridge-covariance", "Developed the first-moment comparison, sharp covariance "
         "inequality and ground state applications.",
         "Check the asymmetric signs in Lemma 2.2 and the passage from finite bridges "
         "to stationary ground state processes."),
        ("character-ratios", "Developed the Schur ratio criterion, covariance comparison "
         "and mixed Hessian estimates.",
         "Review the factor of two in Proposition 3.1, the large-time normalization "
         "and the multiplicity range for nonreduced systems."),
        ("radial-bridges", "Developed the endpoint coupling, mixed derivative comparison "
         "and winding application.",
         "Read after the covariance and character arguments. The comparison uses orbit "
         "averages. Check the joint choice of couplings at singular endpoints."),
        ("heat-hessian", "Developed the matrix heat equation comparison, strict boundary "
         "estimates and gap ordering for bridges.",
         "Focus on the matrix estimate. Compare the scalar corollary with the inverse-time "
         "concavity paper to avoid duplicate claims."),
        ("gap-derivatives", "Developed the graph argument for third derivatives and "
         "its applications to heat and winding statistics.",
         "Check regularization at the boundary, preservation of the tensor cone and the "
         "clock change. The time variables at the two ends are independent."),
        ("cutoff", "Developed the trace expansion, estimates for representations of large "
         "degree, quotient profiles and central sign tests.",
         "Check the decay-time convention and the terms involving determinant characters. "
         "Compare the profiles with the known cutoff theorem before claiming priority."),
    ],
    "Circle heat and zeros": [
        ("winding-limit", "Developed the elliptic limit, discretization estimates, "
         "integer-scale winding law and central heat asymptotics.",
         "Check the critical-time error and matching at both ends of the open transition. "
         "Compare with the drifted circle model and the critical window of Buckingham and Liechty."),
        ("theta-string", "Developed the equilibrium measure argument, spectral transforms "
         "and limiting string calculations.",
         "Check unitarity, the endpoint limits of the spectral measure and the continuation "
         "of the boundary response."),
        ("zero-contraction", "Developed the trajectory classification, contraction and "
         "recovery arguments and formalized selected claims in Lean.",
         "Review existence at collisions, uniqueness with one shift fixed and how the "
         "first differing character selects the asymptotic rate."),
        ("cyclic-order", "Developed the graph estimate, cyclic couplings and sharp expansion "
         "and proved the velocity comparison in Lean.",
         "Read with the trajectory classification. Check the transpose coupling and the "
         "need for realizable perturbations in the sharp asymptotic estimate."),
        ("winding-tp", "Developed the cyclic determinant argument and the proof of "
         "strict positivity with confluent endpoints.",
         "Check the large-circle limit and strictness when rows coalesce. Compare with "
         "the distinct total positivity assertion for the edge law."),
        ("strict-hurwitz", "Developed the strict minor criterion and winding application.",
         "Check necessity of the three separate obstructions and strictness under "
         "infinite products. Compare with existing nonnegativity criteria."),
        ("beta-schwarz", "Developed the Schwarzian classification, crossing counts and "
         "asymptotics for tilted beta means.",
         "Review the two different half-lines, the separate critical point and the "
         "asymptotic location of a crossing at a parameter threshold."),
    ],
    "Winding laws": [
        ("winding-averages", "Developed the beta mixture criterion, recovery of time weights "
         "and instantaneous sign tests and generated the figure.",
         "Check the boundary argument and the absence of moment assumptions. The "
         "averaged comparison and the instantaneous sign have different scopes."),
        ("winding-flow", "Developed the conditioned covariance identity, evolution "
         "equations and transport comparison.",
         "Check the constant term in the bilinear identity and conditioning with "
         "infinitely many Bernoulli variables."),
        ("su-order", "Developed the finite-walk construction, factorization and "
         "strict total positivity theorem for the edge law.",
         "Check removal of zeros before the Gaussian limit and the sign of the "
         "moving-turn derivative. Strict motion in time is a separate question."),
        ("su-recovery", "Developed the reconstruction from tail samples, stability "
         "estimates and sharp finite sample count.",
         "Use the trajectory classification and edge order theorem first. Check recovery "
         "of the marked angle when the endpoints have rotational symmetry."),
        ("su-thresholds", "Developed the cluster limit, finite price reconstruction "
         "and variance and mode estimates.",
         "Keep this short-time inverse problem distinct from the positive-time result. "
         "Check the repeated-angle and lost-variance cases."),
        ("cut-expansion", "Developed the degree-uniform expansion, connected trace estimates "
         "and applications to winding zeros.",
         "Check the rectangular norm, the signs under joining traces and the distinction "
         "between a convergent time expansion and an inverse-degree asymptotic expansion."),
    ],
    "Centers and moving points": [
        ("central-heat", "Developed the interpolation formula, strict jump-rate inequalities "
         "and central sampling comparison.",
         "Separate the flat grid from the group kernel. Review the positivity argument "
         "away from the grid and the change of sampling point."),
        ("su-central-order", "Developed the gap comparison, zero dynamics and ordering "
         "of central heat ratios.",
         "Check the transfer from the line to periodic coefficients. Ratios compare "
         "central vertices. They do not imply spatial order on all rays."),
        ("su-linear", "Developed the peak theorem, ordering, uniform profile and "
         "estimates for tilted coefficients.",
         "Review together with su-peaks. The ordering and the uniqueness conclusions "
         "have different ranges of labels. Keep the sharper companion estimates together."),
        ("su-bulk", "Developed the first corrections to both locations and the "
         "uniform estimates for neighboring coefficients.",
         "Read with su-saddle. Consider a single account of the regular regimes. "
         "Check error control one label away from symmetry."),
        ("su-saddle", "Developed the large-winding contour argument, point locations "
         "and neighboring winding ratios.",
         "Compare the regular estimates with su-bulk before separate submission. "
         "Check uniformity as physical time decreases to zero."),
        ("su-critical", "Developed the Painlevé II approximation, energy estimates and "
         "control of neighboring velocities.",
         "Check the transition from each regular regime and relative errors when the "
         "leading velocities agree. The conclusion concerns sufficiently large degrees."),
        ("su-times", "Developed the two endpoint estimates and the uniform large-degree "
         "argument for strict motion at all heat times.",
         "Read with su-motion for degrees 4–12. A possible gap remains above degree 12 "
         "and below the unspecified large-degree threshold. The mean inequality in 01 "
         "holds without that restriction."),
    ],
    "Four-point inequalities": [
        ("rank-one", "Developed the Jacobi comparison, midpoint and matrix bounds "
         "and the four-factor inequality in rank one.",
         "Read with price-products. Consider combining the rank-one argument with "
         "the treatment of local factors before submission."),
        ("price-products", "Developed the reduction to great circles, mixture argument "
         "and equality conditions for quotients.",
         "Check the association after diagonal weighting and the coupled flat factors. "
         "Avoid duplicating the rank-one proof."),
        ("price-quotients", "Developed the graph cancellation argument, relative "
         "large-time estimates and equality classification.",
         "Use this manuscript for general compact groups. Check the torus frequencies "
         "and keep the explicit bounds from price-groups as supporting work."),
        ("price-short", "Developed the comparison near the cut, sharp distance "
         "coefficient and matrix bound at short times.",
         "Check uniformity when minimizing families have more than one component. "
         "The time range here is short and the space is locally irreducible."),
        ("price-su3", "Developed the angular and Hessian comparisons and the "
         "computer-assisted proof for SU(3).",
         "Check the noncommuting displacements, crossing a cut and the finite matrix "
         "coefficient enclosures. The full theorem is specific to SU(3)."),
        ("gaussian-heat", "Developed the flat equality criterion, fourth-order estimate "
         "and relative entropy comparison.",
         "Check the product decomposition at intersecting equality sets, and the passage "
         "from the fourth cumulant to a bound at matched covariance."),
    ],
    "Grassmannians and spheres": [
        ("heat-profiles", "Developed the angular order argument, critical manifold "
         "analysis and transition-kernel obstruction.",
         "Compare the group statements with 02. Keep the Grassmannian claims, time "
         "comparison and limitation for real transition kernels in focus."),
        ("moving-zeros", "Developed the Jacobi zero motion, particle approximation "
         "and the ordered Grassmannian comparison.",
         "Review the entire-function limit and strict velocity of every zero. "
         "The real Grassmannian application concerns two-planes in four dimensions."),
        ("entropy", "Developed the binary subspace induction, strictness criterion "
         "and limiting effective coupling.",
         "Check prior work on frustrated Ising systems and entropy inequalities. "
         "This argument is also used for the antipodal quotients."),
        ("antipodal", "Developed the time comparison on antipodal quotients and "
         "the certificate for the example with a reversal.",
         "Review after the entropy and rank-one arguments. The time comparison of "
         "normalized heat is compatible with a spatial rise at all times."),
        ("cold-spots", "Developed the critical orbit reduction, fourth-order estimates "
         "and the certificate of collapse of a circle of minima.",
         "Review the normal indices and degenerate fourth-order terms. The collapse and "
         "the reversal in the antipodal paper occur at distinct times."),
    ],
}
