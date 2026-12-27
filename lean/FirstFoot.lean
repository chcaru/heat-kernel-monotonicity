/-
All integer winding labels, all inner projections and exact integrated contrasts.
The first-segment consequences are restated below.
-/
import FirstFoot.ArcRank
import FirstFoot.GapDichotomy
import FirstFoot.PivotDerivative
import FirstFoot.IntegerInversion
import FirstFoot.WideStrip
import FirstFoot.GapProbability
import FirstFoot.GapPrice
import FirstFoot.ProjectionScalar
import FirstFoot.SharpRange
import FirstFoot.ContourData
import FirstFoot.RayData
import FirstFoot.DualAll
import FirstFoot.LatSegment
import FirstFoot.RadialInterval
import FirstFoot.PhysicalTime
import FirstFoot.MatrixRise
import FirstFoot.WeylSolution
import FirstFoot.CentralRanges
import FirstFoot.GeometricCriterion
import FirstFoot.ContourImplicit
import FirstFoot.ContourPotential
import FirstFoot.FromMotion
import FirstFoot.ArcWeights
import FirstFoot.CircleRatio
import FirstFoot.WindingDerivative
import FirstFoot.Vacancy
import FirstFoot.CumulativeMix

open Finset MeasureTheory Filter

namespace HeatKernel.FirstFoot

/-- An auxiliary result for a mixture of probability masses.
The actual winding law uses the cumulative mixture in
`mean_lt_one_of_products`. The two mixtures have the same first
moment and can have different distributions. -/
theorem mean_lt_one_of_analytic_data {n : ℕ} (m : Motion n) {T : ℝ} (ht : 0 < T)
    {p q v : IntegerLaw} {r : ℤ → IntegerLaw} {d g : ℤ → ℝ} {η : ℝ}
    (hg : Field signedBose (m.X T) (correction g))
    (hd : ∀ i, m.v T i / 2 = g i + m.turn.val - (r i).mean)
    (hmix : p.Mixture q η d r)
    (hreg : HasSum (fun i => d i * (g i - 1)) (-η/2 * ((q.mean-1) + (v.mean-1))))
    (hη : 0 < η) (hH : q.mean < 1) (hV : 1 < v.mean)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (x : Ω → ℝ) (K : Ω → ℝ → ℝ)
    (hx : ∀ᵐ z ∂μ, InStrip n T (fun i : ℕ => m.X T i) (x z))
    (hk : ∀ᵐ z ∂μ, RatioKernel T (K z))
    (harc : HasSum (fun i : ℤ => d i * m.residual T g (i%n).toNat)
      (∫ z, ∑ i ∈ range n, K z (m.X T i - x z) * m.residual T g i ∂μ)) :
    p.mean < 1 := by
  rw [← p.tailMean_eq]
  refine mean_of_motion m ht (cdf := p.cdf) (h := fun i => (r i).mean) hg hd hmix.nonneg
    ?_ hreg hη (sub_neg.mpr hH) (sub_pos.mpr hV) μ x K hx hk harc
  rw [p.tailMean_eq]
  exact hmix.centered_mean

/-- Auxiliary mass mixture with concrete hyperbolic kernels. The analytic input
for the weights is just the coefficient formula for each label on a
common measure space. Nonnegativity, total mass, folding, and the strict
circle-to-line comparison are theorems. -/
theorem mean_lt_one_of_arc {n : ℕ} (m : Motion n) {T : ℝ} (ht : 0 < T)
    {p q v : IntegerLaw} {r : ℤ → IntegerLaw} {d g : ℤ → ℝ} {η : ℝ}
    (hg : Field signedBose (m.X T) (correction g))
    (hd : ∀ i, m.v T i / 2 = g i + m.turn.val - (r i).mean)
    (hatoms : ∀ j, HasSum (fun i => d i * (r i).mass j) (p.mass j - η*q.mass j))
    (hreg : HasSum (fun i => d i * (g i - 1)) (-η/2 * ((q.mean-1) + (v.mean-1))))
    (hη : 0 < η) (hH : q.mean < 1) (hV : 1 < v.mean)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}
    (hx : ∀ᵐ z ∂μ, InStrip n T (fun i : ℕ => m.X T i) (x z))
    (ha : ArcWeights (m.X T) d μ x θ) : p.mean < 1 := by
  have hmix : p.Mixture q η d r := ⟨ha.nonneg,hatoms⟩
  exact mean_lt_one_of_analytic_data m ht hg hd hmix hreg hη hH hV μ x
    (fun z => Circle.K T (Real.cos (θ z))) hx
    (ha.angle.mono fun _ hz => (Circle.valid_cos hz).kernel ht)
    (ha.fold (m.row T ht) hmix.total.summable (m.residual T g))

/-- The first-foot reduction with all tilted and conditional laws constructed.
For the heat application the trajectories have degrees n−1, n, n+1.
Only the displayed analytic data remain as inputs. -/
theorem mean_lt_one_of_products {n m r : ℕ} (M : Motion n)
    (Y : Trajectory m) (Z : Trajectory r) {T : ℝ} (ht : 0 < T)
    (hm : 3 ≤ m) (hy : Y.flatEnd) (hz : Adjacent M.turn.val M.trajectory Z)
    {p : IntegerLaw} {d g : ℤ → ℝ} {η : ℝ}
    (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
    (hcdf : ∀ j, HasSum (fun i => d i * vacancy (Y.X T) (M.X T i) j)
      (p.cdf j - η*M.emptyAt Y Z ht j))
    (hreg : HasSum (fun i => d i * (g i - 1))
      (-η/2 * (((M.triple Y Z ht).conditionalH.mean-1) +
        ((M.triple Y Z ht).conditionalV.mean-1))))
    (hη : 0 < η)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}
    (hx : ∀ᵐ z ∂μ, InStrip n T (fun i : ℕ => M.X T i) (x z))
    (ha : ArcWeights (M.X T) d μ x θ) : p.mean < 1 := by
  obtain ⟨hH,hV⟩ := M.conditional_signs Y Z ht hm hy hz hg hd
  have hmix : CumulativeMix (Y.X T) (M.X T) p (M.emptyAt Y Z ht) η d := ⟨ha.nonneg,hcdf⟩
  have he := M.vacancy_sum Y Z ht
  have hs := hmix.total (Y.row T ht) ht he
  rw [← p.tailMean_eq]
  refine mean_of_motion M ht (cdf := p.cdf) (h := fun i => (M.tilts Y ht i).mean) hg hd ha.nonneg
    ?_ hreg hη (sub_neg.mpr hH) (sub_pos.mpr hV) μ x
    (fun z => Circle.K T (Real.cos (θ z))) hx
    (ha.angle.mono fun _ hz => (Circle.valid_cos hz).kernel ht)
    (ha.fold (M.row T ht) hs.summable (M.residual T g))
  rw [p.tailMean_eq]
  exact hmix.weighted (Y.row T ht) ht he

/-- Derive the regular-part identity and the positive scalar from the
adjacent determinant identity on the first annulus. The CDF and arc
coefficients use the very same test series. -/
theorem mean_lt_one_of_coefficients {n m r : ℕ} (M : Motion n)
    (Y : Trajectory m) (Z : Trajectory r) {T : ℝ} (ht : 0 < T)
    (hm : 3 ≤ m) (hy : Y.flatEnd) (hz : Adjacent M.turn.val M.trajectory Z)
    {p : IntegerLaw} {B g : ℤ → ℝ} {a : ℝ}
    (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
    (hw : M.MinorIdentity Y Z ht B a)
    (hcdf : ∀ j, HasSum (fun i => M.weights T B i * vacancy (Y.X T) (M.X T i) j)
      (p.cdf j - M.eta Y Z ht a * M.emptyAt Y Z ht j))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}
    (hx : ∀ᵐ z ∂μ, InStrip n T (fun i : ℕ => M.X T i) (x z))
    (ha : ArcWeights (M.X T) (M.weights T B) μ x θ) : p.mean < 1 :=
  mean_lt_one_of_products M Y Z ht hm hy hz hg hd hcdf (hw.regular hg)
    (M.eta_pos Y Z ht hw.scale) hx ha

/-- The pinned coefficient law, constructed without a CDF assumption.
All integer labels have positive mass and the mean is strictly below one. -/
theorem mean_lt_one_of_minor {n m r : ℕ} (M : Motion n)
    (Y : Trajectory m) (Z : Trajectory r) {T : ℝ} (ht : 0 < T)
    (hm : 3 ≤ m) (hy : Y.flatEnd) (hz : Adjacent M.turn.val M.trajectory Z)
    {B g : ℤ → ℝ} {a : ℝ}
    (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
    (hw : M.MinorIdentity Y Z ht B a)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}
    (hx : ∀ᵐ z ∂μ, InStrip n T (fun i : ℕ => M.X T i) (x z))
    (ha : ArcWeights (M.X T) (M.weights T B) μ x θ) :
    ∃ p : IntegerLaw, p.cdf = M.pinned Y ht B ∧ p.Full ∧ p.mean < 1 := by
  refine ⟨hw.law hg hd ha.nonneg,hw.recover hg hd ha.nonneg,hw.full hg hd ha.nonneg,?_⟩
  refine mean_lt_one_of_coefficients M Y Z ht hm hy hz hg hd hw ?_ hx ha
  rw [hw.recover]
  exact hw.cdf

/-- The defining differentiated-tail version. The only assumptions on the
deformation are local differentiability, a summable derivative bound at
every real tilt, normalization and the bilinear adjacent-minor equation.
The trajectories, their adjacent velocities and the arc are still inputs. -/
theorem mean_lt_one_of_derivative {n m r : ℕ} (M : Motion n)
    (Y : Trajectory m) (Z : Trajectory r) {T : ℝ} (ht : 0 < T)
    (hm : 3 ≤ m) (hy : Y.flatEnd) (hz : Adjacent M.turn.val M.trajectory Z)
    {g : ℤ → ℝ} {b : ℝ} (A : Laurent.Deformation (M.P ht))
    (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
    (hb : 0 < b) (hw : M.AdjacentMinor Y Z ht A.B b)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x θ : Ω → ℝ}
    (hx : ∀ᵐ z ∂μ, InStrip n T (fun i : ℕ => M.X T i) (x z))
    (ha : ArcWeights (M.X T) (M.weights T A.B) μ x θ) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (M.steinAt Y ht A j) (-p.cdf j) 0) ∧
      p.Full ∧ p.mean < 1 := by
  have he := M.minor Y Z ht hb A.zero A.summable.1 A.summable.2 hw
  obtain ⟨p,hp,hf,hl⟩ := mean_lt_one_of_minor M Y Z ht hm hy hz hg hd he hx ha
  exact ⟨p,fun j => by rw [hp]; exact hw.derivative j,hf,hl⟩

/-- No measure or integral representation is an input. Only a continuous
choice of regular points of the explicitly defined real level in the
prescribed strip and a condition on its top endpoint are required for
the contour argument. -/
theorem mean_lt_one_of_graph {n m r : ℕ} (M : Motion n)
    (Y : Trajectory m) (Z : Trajectory r) {T : ℝ} (ht : 0 < T)
    (hm : 3 ≤ m) (hy : Y.flatEnd) (hz : Adjacent M.turn.val M.trajectory Z)
    {g : ℤ → ℝ} {b : ℝ} (A : Laurent.Deformation (M.P ht))
    (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
    (hb : 0 < b) (hw : M.AdjacentMinor Y Z ht A.B b)
    {x : ℝ → ℝ} (hc : ContinuousOn x (Set.Icc 0 Real.pi))
    (htop : Inside (M.X T) (x Real.pi))
    (hx : ∀ t ∈ Set.Ioo 0 Real.pi, InStrip n T (fun i : ℕ => M.X T i) (x t))
    (hl : ∀ t ∈ Set.Ioo 0 Real.pi,
      (Contour.potential (M.first T) A.B (Contour.pt (x t) t)).im = 0)
    (hu : ∀ t ∈ Set.Ioo 0 Real.pi,
      0 < (Contour.field (M.first T) A.B (Contour.pt (x t) t)).im) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (M.steinAt Y ht A j) (-p.cdf j) 0) ∧
      p.Full ∧ p.mean < 1 := by
  have H : ∀ t ∈ Set.Ioo 0 Real.pi, DifferentiableAt ℝ x t := by
    intro t hs
    have he := isOpen_Ioo.mem_nhds hs
    exact (Contour.implicit_deriv (Contour.gradient A (M.first T))
      (hc.continuousAt (Filter.mem_of_superset he Set.Ioo_subset_Icc_self))
      (Filter.eventually_of_mem he hl) (hu t hs).ne').differentiableAt
  have G := Contour.graph A (M.first T) hc H hl hu
  have hwts := G.weights (M.row T ht).toOrderedLift (M.inside ht)
    A.summable.1 A.zero (Contour.central _ _) htop
  exact mean_lt_one_of_derivative M Y Z ht hm hy hz A hg hd hb hw
    ((Contour.interior _ _).mono hx) hwts

/-- The only new information about F is a lift with directional
inequalities, real boundary data and the two normalized phase
bounds. The real curve and its bounds are proved from them. -/
theorem mean_lt_one_of_rays {n m r : ℕ} (M : Motion n)
    (Y : Trajectory m) (Z : Trajectory r) {T : ℝ} (ht : 0 < T)
    (hm : 3 ≤ m) (hy : Y.flatEnd) (hz : Adjacent M.turn.val M.trajectory Z)
    {g : ℤ → ℝ} {b : ℝ} (A : Laurent.Deformation (M.P ht))
    (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
    (hb : 0 < b) (hw : M.AdjacentMinor Y Z ht A.B b)
    {a : ℝ → ℝ → ℝ} {ρ β : ℝ}
    (hphase : Contour.PhaseData (M.X T) (Contour.field (M.first T) A.B) a ρ β) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (M.steinAt Y ht A j) (-p.cdf j) 0) ∧
      p.Full ∧ p.mean < 1 := by
  obtain ⟨x,hc,htop,hx,hl,hu⟩ := hphase.curve (M.row T ht)
  exact mean_lt_one_of_graph M Y Z ht hm hy hz A hg hd hb hw hc htop hx hl hu

/-- The input on the complex derivative is a single product identity.
All phase, directional and contour conclusions follow in the proof. -/
theorem mean_lt_one_of_interlacing {n m r : ℕ} (M : Motion n)
    (Y : Trajectory m) (Z : Trajectory r) {T : ℝ} (ht : 0 < T)
    (hm : 3 ≤ m) (hy : Y.flatEnd) (hz : Adjacent M.turn.val M.trajectory Z)
    {g : ℤ → ℝ} {b : ℝ} (A : Laurent.Deformation (M.P ht))
    (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
    (hb : 0 < b) (hw : M.AdjacentMinor Y Z ht A.B b)
    {U : ℤ → ℝ} (hu : RayCount.Gaps (M.X T) U)
    (hf : RayCount.Splits U (M.first T) (Contour.field (M.first T) A.B)) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (M.steinAt Y ht A j) (-p.cdf j) 0) ∧
      p.Full ∧ p.mean < 1 := by
  exact mean_lt_one_of_rays M Y Z ht hm hy hz A hg hd hb hw (hf.phase_data M ht hu)

/-- The adjacent coefficient equation gives the interlacing, all phase
information and the contour without any of them as hypotheses. -/
theorem mean_lt_one_of_adjacent_minor {n m r : ℕ} (M : Motion n)
    (Y : Trajectory m) (Z : Trajectory r) {T : ℝ} (ht : 0 < T)
    (hm : 3 ≤ m) (hy : Y.flatEnd) (hz : Adjacent M.turn.val M.trajectory Z)
    {g : ℤ → ℝ} {b : ℝ} (A : Laurent.Deformation (M.P ht))
    (hg : Field signedBose (M.X T) (correction g))
    (hd : ∀ i, M.v T i / 2 = g i + M.turn.val - (M.tilts Y ht i).mean)
    (hb : 0 < b) (hw : M.AdjacentMinor Y Z ht A.B b)
    (hn : m+r = 2*n) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (M.steinAt Y ht A j) (-p.cdf j) 0) ∧
      p.Full ∧ p.mean < 1 := by
  obtain ⟨U,hu,hf⟩ := Sampling.interlacing M Y Z ht hn A hb hw
  exact mean_lt_one_of_interlacing M Y Z ht hm hy hz A hg hd hb hw hu hf

/-- The three bilinear equations with canonical products generate the
full dynamical input, at every positive time. -/
theorem mean_lt_one_of_bilinear {m : ℕ} (h : Jets.Triple m) {T b : ℝ} (ht : 0 < T)
    (A : Laurent.Deformation (h.motion.P ht)) (hb : 0 < b)
    (hw : h.motion.AdjacentMinor h.lower h.upper ht A.B b) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (h.motion.steinAt h.lower ht A j) (-p.cdf j) 0) ∧
      p.Full ∧ p.mean < 1 :=
  mean_lt_one_of_adjacent_minor h.motion h.lower h.upper ht h.degree h.flat h.adjacent
    A (Jets.field (h.X.tail ht)) (h.speed ht) hb hw (by omega)

/-- Terminal slopes now suffice. The force law and the initial
velocities follow from the products and the bilinear equations. -/
theorem mean_lt_one_of_terminal {m : ℕ} (h : Cooling.Data m) {T b : ℝ} (ht : 0 < T)
    (A : Laurent.Deformation (h.triple.motion.P ht)) (hb : 0 < b)
    (hw : h.triple.motion.AdjacentMinor h.triple.lower h.triple.upper ht A.B b) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (h.triple.motion.steinAt h.triple.lower ht A j)
      (-p.cdf j) 0) ∧ p.Full ∧ p.mean < 1 :=
  mean_lt_one_of_bilinear h.triple ht A hb hw

/-- Two banks of scalar backward heat solutions, their real product
factorizations, terminal positions and the local turn variation suffice.
Both determinant identities are consequences. -/
theorem mean_lt_one_of_wronskians {m : ℕ} (h : Wronskians.Data m) {T : ℝ} (ht : 0 < T)
    (A : Laurent.Deformation (h.M.P ht))
    (ha : Wronskians.Turn h.f T h.turn.val (h.M.first T) A) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (h.M.steinAt h.cooling.triple.lower ht A j)
      (-p.cdf j) 0) ∧ p.Full ∧ p.mean < 1 := by
  obtain ⟨b,hb,hw⟩ := h.neighboring ht A ha
  exact mean_lt_one_of_terminal h.cooling ht A hb hw

/-- The differentiated tail now uses the Gaussian determinant
coefficients, with no freely chosen deformation or scalar heat data. -/
theorem mean_lt_one_of_gaussian_products {m : ℕ} (h : Gaussian.Data m) {T : ℝ} (ht : 0 < T) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (Gaussian.tauAt m ht h.turn.val (h.Y.X T j))
      (-p.cdf j) 0) ∧ p.Full ∧ p.mean < 1 := by
  obtain ⟨A,ha,he⟩ := h.inputs ht
  obtain ⟨p,hp,hf,hm⟩ := mean_lt_one_of_wronskians h.wr ht A ha
  exact ⟨p,fun j => by rw [← he]; exact hp j,hf,hm⟩

/-- The terminal slopes and initial velocities follow from the
three real product identities on ordered paths. -/
theorem mean_lt_one_of_zero_products_at {m : ℕ} (hm : 3 ≤ m) (D : EdgeTurn (m+1))
    {Y : Jets.Path m} {X : Jets.Path (m+1)} {Z : Jets.Path (m+2)}
    (hy : Gaussian.Product Y m 0 (m+1) D.val)
    (hx : Gaussian.Product X m 1 m D.val)
    (hz : Gaussian.Product Z m 2 (m+1) D.val)
    {T : ℝ} (ht : 0 < T) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (Gaussian.tauAt m ht D.val (Y.X T j))
      (-p.cdf j) 0) ∧ p.Full ∧ p.mean < 1 :=
  mean_lt_one_of_gaussian_products (Terminal.data hm D hy hx hz) ht

theorem mean_lt_one_of_zero_products {m : ℕ} (hm : 3 ≤ m)
    {Y : Jets.Path m} {X : Jets.Path (m+1)} {Z : Jets.Path (m+2)}
    (hy : Gaussian.Product Y m 0 (m+1) (foot (m+1)))
    (hx : Gaussian.Product X m 1 m (foot (m+1)))
    (hz : Gaussian.Product Z m 2 (m+1) (foot (m+1)))
    {T : ℝ} (ht : 0 < T) :
    ∃ p : IntegerLaw, (∀ j, HasDerivAt (Gaussian.tau m ht (Y.X T j))
      (-p.cdf j) 0) ∧ p.Full ∧ p.mean < 1 :=
  mean_lt_one_of_zero_products_at hm (.projection (by omega)) hy hx hz ht

open ThetaRows

/-- A cycle of strict alternating signs for each size, at every time,
implies existence, uniqueness, full support and the strict mean bound
for the law defined by the differentiated determinant tail. -/
theorem mean_lt_one_of_alternation_at {m : ℕ} (hm : 3 ≤ m) (D : EdgeTurn (m+1))
    (h : ∀ r : ℕ, r ≤ 2 → Good m r D.val)
    {T : ℝ} (ht : 0 < T) :
    ∃ p : IntegerLaw, LawAt m ht D.val p ∧ (∀ q, LawAt m ht D.val q → q = p) ∧
      p.Full ∧ p.mean < 1 := by
  obtain ⟨Y,X,Z,hy,hx,hz⟩ := products_at D h hm
  obtain ⟨p,hp,hf,he⟩ := mean_lt_one_of_zero_products_at hm D hy hx hz ht
  have hl : LawAt m ht D.val p :=
    ⟨Y.X T,lower_of_product (by omega) (h 0 (by decide)) hy ht,hp⟩
  exact ⟨p,hl,fun q hq => hq.unique (h 0 (by decide)) (by omega) hl,hf,he⟩

theorem mean_lt_one_of_alternation {m : ℕ} (hm : 3 ≤ m) (h : Three m)
    {T : ℝ} (ht : 0 < T) :
    ∃ p : IntegerLaw, FirstLaw m ht p ∧ (∀ q, FirstLaw m ht q → q = p) ∧
      p.Full ∧ p.mean < 1 :=
  mean_lt_one_of_alternation_at hm (.projection (by omega)) h ht

/-- It suffices to exhibit cycles at arbitrarily small positive times.
The bilinear heat equation propagates the signs one degree at a time. -/
theorem mean_lt_one_of_seeds {m : ℕ} (hm : 3 ≤ m) (h : Parabolic.Seeds m)
    {T : ℝ} (ht : 0 < T) :
    ∃ p : IntegerLaw, FirstLaw m ht p ∧ (∀ q, FirstLaw m ht q → q = p) ∧
      p.Full ∧ p.mean < 1 :=
  mean_lt_one_of_alternation hm (h.three (by omega)) ht

section FirstSegment

variable {n : ℕ} {T D : ℝ}

/-- The positive half-open edge interval ends at the first projection. -/
def firstInterval (n : ℕ) := Set.Ioc (0:ℝ) (1 / ((n-1:ℕ):ℝ))

theorem firstInterval_open (hn : 4 ≤ n) (hD : D ∈ firstInterval n) :
    D ∈ Set.Ioo (0:ℝ) 1 := by
  have h := (Terminal.foot_range (show 3 ≤ n-1 by omega)).2
  rw [Edge.foot_eq] at h
  exact ⟨hD.1,hD.2.trans_lt h⟩

/-- The same structural argument works on the whole segment, for all times. -/
theorem first_segment (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    ∃ p : IntegerLaw, LawAt (n-1) ht D p ∧ (∀ q, LawAt (n-1) ht D q → q = p) ∧
      p.Full ∧ p.mean < 1 := by
  have hh : D ∈ leftInterval n 1 := by simpa only [leftInterval,Nat.cast_one,firstInterval] using hD
  simpa only [Nat.sub_self,lawFrom_first,Nat.cast_one] using
    (left_segment (by decide : 0 < 1) hn ht hh)

theorem segment_law_exists_unique (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    ∃! p : IntegerLaw, LawAt (n-1) ht D p := by
  obtain ⟨p,hp,hu,_⟩ := first_segment hn ht hD
  exact ⟨p,hp,hu⟩

/-- The defining CDF alone selects the law, as for L₁ at the projection. -/
noncomputable def L₁At (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) : IntegerLaw :=
  (segment_law_exists_unique hn ht hD).exists.choose

theorem L₁At_spec (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    LawAt (n-1) ht D (L₁At hn ht hD) :=
  (segment_law_exists_unique hn ht hD).exists.choose_spec

theorem segment_mean_of_law (hn : 4 ≤ n) {ht : 0 < T} (hD : D ∈ firstInterval n)
    {p : IntegerLaw} (hp : LawAt (n-1) ht D p) : p.Full ∧ p.mean < 1 := by
  obtain ⟨q,_,hu,hq⟩ := first_segment hn ht hD
  rw [hu _ hp]
  exact hq

theorem mean_at_lt_one (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    (L₁At hn ht hD).mean < 1 :=
  (segment_mean_of_law hn hD (L₁At_spec hn ht hD)).2

theorem segment_paper_law (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n)
    {A : ℝ → ℤ → ℝ} (hA : Edge.Represents (n-1) T A) :
    Edge.PaperLawAt (n-1) T D A (L₁At hn ht hD) :=
  (Edge.paperLawAt_iff (by omega) ht (firstInterval_open hn hD) hA).mpr (L₁At_spec hn ht hD)

theorem segment_cdf (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n)
    {Y : ℤ → ℝ} (hY : Lower (n-1) T Y)
    {A : ℝ → ℤ → ℝ} (hA : Edge.Represents (n-1) T A) (j : ℤ) :
    HasDerivAt (fun y => Edge.tail (A y) (Y j)) (-(L₁At hn ht hD).cdf j) D :=
  (segment_paper_law hn ht hD hA).cdf (by omega) ht hY j

theorem segment_paper_mean (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n)
    {A : ℝ → ℤ → ℝ} (hA : Edge.Represents (n-1) T A) {p : IntegerLaw}
    (hp : Edge.PaperLawAt (n-1) T D A p) : p = L₁At hn ht hD ∧ p.Full ∧ p.mean < 1 := by
  have hf := (Edge.paperLawAt_iff (by omega) ht (firstInterval_open hn hD) hA).mp hp
  exact ⟨(segment_law_exists_unique hn ht hD).unique hf (L₁At_spec hn ht hD),
    segment_mean_of_law hn hD hf⟩

/-- Differentiate the logarithm of the Gaussian-corrected profile in D and then T. -/
theorem segment_mixed (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    HasDerivAt (Mixed.slope (n-1) D) (2*((L₁At hn ht hD).mean-1)) T :=
  Mixed.mixed_at (by omega) ht hD.1 (firstInterval_open hn hD).2 (L₁At_spec hn ht hD)

theorem segment_mixed_neg (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    deriv (Mixed.slope (n-1) D) T < 0 := by
  rw [(segment_mixed hn ht hD).deriv]
  exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (mean_at_lt_one hn ht hD))

theorem segment_slope_strictAntiOn (hn : 4 ≤ n) (hD : D ∈ firstInterval n) :
    StrictAntiOn (Mixed.slope (n-1) D) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ ht => (segment_mixed hn ht hD).continuousAt.continuousWithinAt)
    (fun _ ht => segment_mixed_neg hn (interior_subset ht) hD)

theorem segment_slope_neg (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    Mixed.slope (n-1) D T < 0 :=
  SlopeLimit.corrected_neg (by omega) hD.1 (firstInterval_open hn hD).2
    (segment_slope_strictAntiOn hn hD) ht

theorem segment_pos (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    0 < Mixed.corrected (n-1) T D :=
  Mixed.corrected_pos (by omega) ht hD.1 (firstInterval_open hn hD).2

theorem segment_log_deriv (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    HasDerivAt (fun u => Real.log (Mixed.corrected (n-1) T u)) (Mixed.slope (n-1) D T) D :=
  Mixed.log_slope (by omega) ht hD.1 (firstInterval_open hn hD).2

/-- At every inverse time the corrected profile falls all the way to the projection. -/
theorem segment_strictAntiOn (hn : 4 ≤ n) (ht : 0 < T) :
    StrictAntiOn (Mixed.corrected (n-1) T) (firstInterval n) := by
  have h : StrictAntiOn (fun u => Real.log (Mixed.corrected (n-1) T u)) (firstInterval n) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact fun _ hu => (segment_log_deriv hn ht hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [(segment_log_deriv hn ht (interior_subset hu)).deriv]
      exact segment_slope_neg hn ht (interior_subset hu)
  intro a ha b hb hab
  exact (Real.log_lt_log_iff (segment_pos hn ht hb) (segment_pos hn ht ha)).mp (h ha hb hab)

/-- Comparing two times gives a strict determinant inequality on the full rectangle. -/
theorem segment_ratio (hn : 4 ≤ n) {a b : ℝ}
    (ha : a ∈ firstInterval n) (hb : b ∈ firstInterval n) (hab : a < b) :
    StrictAntiOn (fun t => Mixed.corrected (n-1) t b / Mixed.corrected (n-1) t a)
      (Set.Ioi 0) := by
  intro s hs t ht hst
  let f (u : ℝ) := Real.log (Mixed.corrected (n-1) t u) - Real.log (Mixed.corrected (n-1) s u)
  have hd (u : ℝ) (hu : u ∈ firstInterval n) :
      HasDerivAt f (Mixed.slope (n-1) u t - Mixed.slope (n-1) u s) u :=
    (segment_log_deriv hn ht hu).fun_sub (segment_log_deriv hn hs hu)
  have hf : StrictAntiOn f (firstInterval n) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    · exact fun u hu => (hd u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [(hd u (interior_subset hu)).deriv]
      exact sub_neg.mpr (segment_slope_strictAntiOn hn (interior_subset hu) hs ht hst)
  have hat := segment_pos hn ht ha
  have hbt := segment_pos hn ht hb
  have has := segment_pos hn hs ha
  have hbs := segment_pos hn hs hb
  apply (Real.log_lt_log_iff (div_pos hbt hat) (div_pos hbs has)).mp
  rw [Real.log_div hbt.ne' hat.ne',Real.log_div hbs.ne' has.ne']
  have h := hf ha hb hab
  unfold f at h
  linarith only [h]

end FirstSegment

section SharpSegment

variable {n : ℕ} {T D : ℝ}

/-- The deficit is extended by zero off the physical range of inverse time. -/
noncomputable def deficit (hn : 4 ≤ n) (hD : D ∈ firstInterval n) (t : ℝ) :=
  if ht : 0 < t then 1 - (L₁At hn ht hD).mean else 0

theorem deficit_pos (hn : 4 ≤ n) (hD : D ∈ firstInterval n) (ht : 0 < T) :
    0 < deficit hn hD T := by
  rw [deficit,dif_pos ht]
  exact sub_pos.mpr (mean_at_lt_one hn ht hD)

theorem segment_integral (hn : 4 ≤ n) (hD : D ∈ firstInterval n) :
    IntegrableOn (deficit hn hD) (Set.Ioi 0) ∧
      2 * (∫ t in Set.Ioi (0:ℝ), deficit hn hD t) = Sharp.totalDeficit (n-1) D := by
  refine Sharp.integral (by omega) hD.1 (firstInterval_open hn hD).2 ?_
    (fun _ ht => (deficit_pos hn hD ht).le)
  intro t ht
  apply (segment_mixed hn ht hD).congr_deriv
  rw [deficit,dif_pos ht]
  ring

/-- The upper bound is the exact limit at infinite inverse time. -/
theorem segment_sharp (hn : 4 ≤ n) (ht : 0 < T) (hD : D ∈ firstInterval n) :
    0 < -Mixed.slope (n-1) D T ∧
      -Mixed.slope (n-1) D T < Sharp.totalDeficit (n-1) D := by
  have he := Sharp.slope_atTop (by omega : 0 < n-1) hD.1 (firstInterval_open hn hD).2
  exact ⟨neg_pos.mpr (segment_slope_neg hn ht hD),neg_lt.mp
    (Sharp.strict_end (segment_slope_strictAntiOn hn hD) he ht)⟩

theorem segment_ratio_limits (hn : 4 ≤ n) {a b : ℝ}
    (ha : a ∈ firstInterval n) (hb : b ∈ firstInterval n) (hab : a < b) :
    let R := fun t => Mixed.corrected (n-1) t b / Mixed.corrected (n-1) t a
    Tendsto R (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      Tendsto R atTop (nhds (Sharp.model (n-2) b / Sharp.model (n-2) a)) := by
  refine ⟨Sharp.ratio_zero (by omega) ha.1 (firstInterval_open hn hb).2 hab ?_,?_⟩
  · intro z hz
    exact segment_slope_strictAntiOn hn ⟨ha.1.trans_le hz.1,hz.2.trans hb.2⟩
  · rw [show n-1 = n-2+1 by omega]
    exact Sharp.ratio_limit (n-2) ha.1 (firstInterval_open hn ha).2 hb.1
      (firstInterval_open hn hb).2

theorem segment_ratio_sharp (hn : 4 ≤ n) (ht : 0 < T) {a b : ℝ}
    (ha : a ∈ firstInterval n) (hb : b ∈ firstInterval n) (hab : a < b) :
    let r := Mixed.corrected (n-1) T b / Mixed.corrected (n-1) T a
    Sharp.model (n-2) b / Sharp.model (n-2) a < r ∧ r < 1 :=
  ⟨Sharp.strict_end (f := fun t => Mixed.corrected (n-1) t b / Mixed.corrected (n-1) t a)
      (segment_ratio hn ha hb hab) (segment_ratio_limits hn ha hb hab).2 ht,
    (div_lt_one (segment_pos hn ht ha)).mpr (segment_strictAntiOn hn ht ha hb hab)⟩

/-- Every intermediate corrected slope occurs at exactly one positive inverse time. -/
theorem segment_slope_range (hn : 4 ≤ n) (hD : D ∈ firstInterval n) :
    Set.BijOn (Mixed.slope (n-1) D) (Set.Ioi 0)
      (Set.Ioo (-Sharp.totalDeficit (n-1) D) 0) :=
  Sharp.bijective (fun _ ht => (segment_mixed hn ht hD).continuousAt.continuousWithinAt)
    (segment_slope_strictAntiOn hn hD)
    (SlopeLimit.corrected_limit (by omega) hD.1 (firstInterval_open hn hD).2)
    (Sharp.slope_atTop (by omega) hD.1 (firstInterval_open hn hD).2)

/-- The two sharp ratio bounds characterize the exact range. -/
theorem segment_ratio_range (hn : 4 ≤ n) {a b : ℝ}
    (ha : a ∈ firstInterval n) (hb : b ∈ firstInterval n) (hab : a < b) :
    Set.BijOn (fun t => Mixed.corrected (n-1) t b / Mixed.corrected (n-1) t a)
      (Set.Ioi 0) (Set.Ioo (Sharp.model (n-2) b / Sharp.model (n-2) a) 1) := by
  have hl := segment_ratio_limits hn ha hb hab
  refine Sharp.bijective ?_ (segment_ratio hn ha hb hab) hl.1 hl.2
  intro s hs
  exact ((Sharp.continuous_value (n-1) hs b).div (Sharp.continuous_value (n-1) hs a)
    (segment_pos hn hs ha).ne').continuousWithinAt

end SharpSegment

section FirstFootTheorem

variable {n : ℕ} {T : ℝ}

theorem projection_mem (hn : 4 ≤ n) : foot (n-1+1) ∈ firstInterval n := by
  refine ⟨(Terminal.foot_range (by omega : 3 ≤ n-1)).1,?_⟩
  exact (Edge.foot_eq (n-1)).le

/-- The derivative prescription in the paper defines a unique integer law at
every degree n ≥ 4 and time T > 0. The law has full support and mean below one. -/
theorem first_foot (hn : 4 ≤ n) (ht : 0 < T) :
    ∃ p : IntegerLaw, FirstLaw (n-1) ht p ∧ (∀ q, FirstLaw (n-1) ht q → q = p) ∧
      p.Full ∧ p.mean < 1 := by
  exact first_segment hn ht (projection_mem hn)

theorem first_law_exists_unique (hn : 4 ≤ n) (ht : 0 < T) :
    ∃! p : IntegerLaw, FirstLaw (n-1) ht p := by
  obtain ⟨p,hp,hu,_⟩ := first_foot hn ht
  exact ⟨p,hp,hu⟩

/-- The choice here uses only the defining CDF, without the mean inequality. -/
noncomputable def L₁ (hn : 4 ≤ n) (ht : 0 < T) : IntegerLaw :=
  (first_law_exists_unique hn ht).exists.choose

theorem L₁_spec (hn : 4 ≤ n) (ht : 0 < T) :
    FirstLaw (n-1) ht (L₁ hn ht) :=
  (first_law_exists_unique hn ht).exists.choose_spec

theorem L₁At_projection (hn : 4 ≤ n) (ht : 0 < T) :
    L₁At hn ht (projection_mem hn) = L₁ hn ht :=
  (first_law_exists_unique hn ht).unique (L₁At_spec hn ht (projection_mem hn)) (L₁_spec hn ht)

theorem winding_one (hn : 4 ≤ n) (ht : 0 < T) :
    winding (by decide : 0 < 1) hn ht = L₁ hn ht := by
  apply (first_law_exists_unique hn ht).unique _ (L₁_spec hn ht)
  have h := windingAt_spec (by decide : 0 < 1) hn ht
    (left_projection_mem (by decide : 0 < 1) hn)
  rw [Nat.sub_self,lawFrom_first] at h
  unfold FirstLaw
  rw [Edge.foot_eq]
  rw [← Nat.cast_one (R := ℝ)]
  exact h

theorem L₁_cdf (hn : 4 ≤ n) (ht : 0 < T) {Y : ℤ → ℝ} (hY : Lower (n-1) T Y) (j : ℤ) :
    HasDerivAt (Gaussian.tau (n-1) ht (Y j)) (-(L₁ hn ht).cdf j) 0 := by
  obtain ⟨U,hu,h⟩ := L₁_spec hn ht
  rw [(DualHeat.lower_exists_unique (by omega : 0 < n-1) ht).unique hY hu]
  exact h j

theorem first_mean_of_law (hn : 4 ≤ n) {ht : 0 < T} {p : IntegerLaw}
    (hp : FirstLaw (n-1) ht p) : p.Full ∧ p.mean < 1 := by
  obtain ⟨q,_,hu,hq⟩ := first_foot hn ht
  rw [hu _ hp]
  exact hq

/-- For every n ≥ 4 and every positive time, E[L₁] < 1. -/
theorem mean_lt_one (hn : 4 ≤ n) (ht : 0 < T) : (L₁ hn ht).mean < 1 :=
  (first_mean_of_law hn (L₁_spec hn ht)).2

theorem first_moment (hn : 4 ≤ n) (ht : 0 < T) :
    Summable (fun j : ℤ => (j:ℝ)*(L₁ hn ht).mass j) ∧
      (∑' j : ℤ, (j:ℝ)*(L₁ hn ht).mass j) < 1 :=
  ⟨(L₁ hn ht).integrable,mean_lt_one hn ht⟩

theorem paper_law (hn : 4 ≤ n) (ht : 0 < T) :
    Edge.Law (n-1) T (Edge.coeff (n-1) T) (L₁ hn ht) :=
  (Edge.law_iff (by omega : 3 ≤ n-1) ht (Edge.represents_coeff _ _)).mpr (L₁_spec hn ht)

/-- In unshifted notation, differentiating the tail at D = 1/(n−1) gives minus
the cumulative probability. A turn-dependent scalar normalization is allowed. -/
theorem paper_cdf (hn : 4 ≤ n) (ht : 0 < T) {Y : ℤ → ℝ} (hY : Lower (n-1) T Y)
    {A : ℝ → ℤ → ℝ} (hA : Edge.Represents (n-1) T A) (j : ℤ) :
    HasDerivAt (fun y => Edge.tail (A y) (Y j)) (-(L₁ hn ht).cdf j) (1/((n-1:ℕ):ℝ)) :=
  (Edge.tail_derivative (by omega : 3 ≤ n-1) ht hA _ _).mpr (L₁_cdf hn ht hY j)

/-- The bound for any law satisfying the printed definition. -/
theorem paper_mean (hn : 4 ≤ n) (ht : 0 < T) {A : ℝ → ℤ → ℝ}
    (hA : Edge.Represents (n-1) T A) {p : IntegerLaw} (hp : Edge.Law (n-1) T A p) :
    p = L₁ hn ht ∧ p.Full ∧ p.mean < 1 := by
  have hf := (Edge.law_iff (by omega : 3 ≤ n-1) ht hA).mp hp
  exact ⟨(first_law_exists_unique hn ht).unique hf (L₁_spec hn ht),first_mean_of_law hn hf⟩

/-- Differentiate in the turn first and then in inverse time. The
normalization includes the Gaussian and the confluent sine power. -/
theorem mixed_identity (hn : 4 ≤ n) (ht : 0 < T) :
    HasDerivAt (Mixed.spatial (n-1)) (2*((L₁ hn ht).mean-1)) T :=
  Mixed.mixed (by omega) ht (L₁_spec hn ht)

theorem mixed_neg (hn : 4 ≤ n) (ht : 0 < T) :
    deriv (Mixed.spatial (n-1)) T < 0 := by
  rw [(mixed_identity hn ht).deriv]
  exact mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr (mean_lt_one hn ht))

/-- The spatial logarithmic derivative strictly decreases on all positive inverse times. -/
theorem spatial_strictAntiOn (hn : 4 ≤ n) :
    StrictAntiOn (Mixed.spatial (n-1)) (Set.Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi _)
    (fun _ ht => (mixed_identity hn ht).continuousAt.continuousWithinAt)
    (fun _ ht => mixed_neg hn (interior_subset ht))

theorem spatial_strictMonoOn (hn : 4 ≤ n) :
    StrictMonoOn (fun t => Mixed.spatial (n-1) (Real.pi^2/t)) (Set.Ioi 0) := by
  intro a ha b hb hab
  change 0 < a at ha
  change 0 < b at hb
  have hp := pow_pos Real.pi_pos 2
  exact spatial_strictAntiOn hn (div_pos hp hb) (div_pos hp ha)
    (div_lt_div_of_pos_left hp ha hab)

/-- All the normalized edge slopes tend to zero at the large physical time end.
This particular limit is uniform over integer labels for each interior turn. -/
theorem edge_limit (hn : 2 ≤ n) {y ε : ℝ} (hy : 0 < y) (hu : y < 1) (hε : 0 < ε) :
    ∀ᶠ s in nhdsWithin 0 (Set.Ioi 0), ∀ j : ℤ, |SlopeLimit.angular (n-1) y j s| < ε :=
  SlopeLimit.uniform_limit (by omega) hy hu hε

theorem spatial_zero_limit (hn : 3 ≤ n) :
    Tendsto (Mixed.spatial (n-1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  SlopeLimit.foot_limit (by omega)

theorem spatial_negative (hn : 4 ≤ n) (ht : 0 < T) : Mixed.spatial (n-1) T < 0 :=
  SlopeLimit.spatial_neg (by omega) (spatial_strictAntiOn hn) ht

/-- The ordinary slope has the same sign as the logarithmic slope. -/
theorem profile_negative (hn : 4 ≤ n) (ht : 0 < T) :
    deriv (Mixed.profile (n-1) T) (1/((n-1:ℕ):ℝ)) < 0 := by
  obtain ⟨h0,h1⟩ := Mixed.foot_open (show 2 ≤ n-1 by omega)
  have hm : 0 < n-1 := by omega
  rw [← Mixed.foot_eq,(SlopeLimit.profile_slope hm ht h0 h1).deriv]
  exact mul_neg_of_pos_of_neg (Mixed.positive hm ht h0 h1) (spatial_negative hn ht)

/-- The positive product which occurs in the dilation formula holds
throughout a left neighborhood of the foot. -/
theorem profile_rise (hn : 4 ≤ n) (ht : 0 < T) :
    let p := 1/((n-1:ℕ):ℝ)
    ∀ᶠ y in nhdsWithin p (Set.Iio p), 0 < y ∧ y < p ∧
      0 < (y-p) * deriv (Mixed.profile (n-1) T) y := by
  dsimp only
  rw [← Mixed.foot_eq]
  exact SlopeLimit.rising (by omega) ht (spatial_negative hn ht)

/-- Interior comparisons on the same minimizing ray. The radii can be
taken arbitrarily close to one, with the turn in a full left neighborhood. -/
theorem radial_examples (hn : 4 ≤ n) (ht : 0 < T) :
    ∀ᶠ y in nhdsWithin (1/((n-1:ℕ):ℝ)) (Set.Iio (1/((n-1:ℕ):ℝ))),
      Radial.Good (n-2) ht y := by
  have he : n-1=n-2+1 := by omega
  have h := spatial_negative hn ht
  rw [he] at h ⊢
  exact Radial.witnesses (by omega) ht h

/-- Any function with these interior heat values, up to a positive factor,
fails radial nonincrease. Only the interior determinant formula is needed. -/
theorem radial_failure (hn : 4 ≤ n) (ht : 0 < T) {H : Wronskians.Vec (n-2+2) → ℝ}
    (h : Radial.Agrees (n-2) T H) : ¬ Radial.Decreases H := by
  obtain ⟨y,hy⟩ := (radial_examples hn ht).exists
  exact Radial.fails h hy

/-- In particular the wrapped Gaussian has the strict interior comparison
on both orientations of the lift. All proper subsegments minimize strictly. -/
theorem wrapped_family (hn : 4 ≤ n) (ht : 0 < T) :
    ∀ᶠ y in nhdsWithin (1/((n-1:ℕ):ℝ)) (Set.Iio (1/((n-1:ℕ):ℝ))),
      Lattice.Segment T (Radial.lift (n-2) y) ∧
      Lattice.Segment T (-Radial.lift (n-2) y) := by
  filter_upwards [radial_examples hn ht] with y hy
  have h := Lattice.segment hy
  exact ⟨h,Lattice.segment_neg h⟩

theorem wrapped_increase (hn : 4 ≤ n) (ht : 0 < T) :
    ∃ w : Fin n → ℝ, Lattice.Segment T w := by
  obtain ⟨y,_,hy⟩ := (wrapped_family hn ht).exists
  have he : n = n-2+2 := by omega
  rw [he]
  exact ⟨_,hy⟩

/-- The wrapped values rise on a whole final interval of a minimizing ray.
The assertion uses the sum at interior points only. -/
theorem wrapped_interval (hn : 4 ≤ n) (ht : 0 < T) :
    ∃ w : Fin n → ℝ, Radial.minimal w ∧ (∀ s ∈ Set.Ico (0:ℝ) 1, Lattice.unique (s • w)) ∧
      ∃ b ∈ Set.Ioo (0:ℝ) 1,
        (∀ s ∈ Set.Ioo b 1, 0 < deriv (fun r : ℝ => Lattice.wrap T (r • w)) s) ∧
        StrictMonoOn (fun r : ℝ => Lattice.wrap T (r • w)) (Set.Ioo b 1) := by
  obtain ⟨y,hy⟩ := (radial_examples hn ht).exists
  have h := Lattice.segment hy
  have hi := Lattice.rising_interval (by omega : 0 < n-2) hy
  have he : n = n-2+2 := by omega
  rw [he]
  exact ⟨_,h.1,h.2.1,hi⟩

/-- A genuine SU(n) one-parameter subgroup minimizing length on every
subsegment up to radius one, for the normalized wrapped Gaussian. -/
theorem matrix_rise (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) :
    Turns.Rises (n := n) (Turns.value (Real.pi^2/t)) := by
  have hT : 0 < Real.pi^2/t := by positivity
  obtain ⟨y,hy⟩ := (radial_examples hn hT).exists
  obtain ⟨b,hb,hd,hi⟩ := Lattice.rising_interval (by omega : 0 < n-2) hy
  have he : n = n-2+2 := by omega
  rw [he]
  exact Turns.rise (by omega) hT (Lattice.segment hy).1
    (Turns.lift_width hy.1 hy.2.2.1) hb hd hi

/-- The same result for the Weyl character series in physical time.
The equality with the normalized wrapped sum, including its scalar,
is proved by Poisson summation in Weyl.heat_eq. The interpretation of
the spectral formula as a heat kernel can also be obtained from
the matrix equation below, without assuming a spectral formula. -/
theorem spectral_rise (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t) :
    Turns.Rises (n := n) (Weyl.density t) := by
  rw [Weyl.density_eq (by omega : 0 < n) ht]
  exact matrix_rise hn ht

/-- No series or wrapping formula for the candidate is required.
The scalar heat evolution with point-source initial character moments
identifies its values also at repeated eigenvalues. -/
theorem heat_obstruction (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t)
    (b : Fin n) {K : ℝ → Turns.SU n → ℝ} (hc : Continuous (K t))
    (hf : Weyl.ClassFunction (K t)) (h : Weyl.HeatTests b K) :
    Turns.Rises (K t) := by
  rw [Weyl.heat_unique b ht hc hf h]
  exact spectral_rise hn ht

/-- Every positive class heat flow with locally uniform decay off its
pole rises on a minimizing subgroup. No Haar integral, pole strength,
character identity or small-time rate is required as input. -/
theorem geometric_rise (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t)
    {b : Fin n} {K : ℝ → Turns.SU n → ℝ} {F : ℝ → Turns.Mat n → ℂ}
    (h : Geometric.Flow b K F) (hd : Geometric.OffPole K)
    (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) : Turns.Rises (K t) := by
  obtain ⟨c,hc,he⟩ := h.proportional hd hp
  exact Geometric.rises_of_scale hc (he t ht) (spectral_rise hn ht)

/-- The same obstruction using the sum of second derivatives of group
values in any negative-trace orthonormal basis or Parseval frame. -/
theorem intrinsic_rise (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t)
    {ι : Type} [Fintype ι] {B : ι → Turns.Mat n} {h : Geometric.Frame B}
    {K : ℝ → Turns.SU n → ℝ} (hc : Geometric.ClassicalFlow h K)
    (hd : Geometric.OffPole K) (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
    Turns.Rises (K t) := by
  obtain ⟨c,he,hv⟩ := hc.proportional (by omega) hd hp
  exact Geometric.rises_of_scale he (hv t ht) (spectral_rise hn ht)

theorem geometric_failure (hn : 4 ≤ n) {t : ℝ} (ht : 0 < t)
    {ι : Type} [Fintype ι] {B : ι → Turns.Mat n} {h : Geometric.Frame B}
    {K : ℝ → Turns.SU n → ℝ} (hc : Geometric.ClassicalFlow h K)
    (hd : Geometric.OffPole K) (hp : ∀ s, 0 < s → ∀ g, 0 < K s g) :
    ¬ Geometric.Nonincreasing (K t) :=
  Geometric.not_nonincreasing (intrinsic_rise hn ht hc hd hp)

end FirstFootTheorem

end HeatKernel.FirstFoot
