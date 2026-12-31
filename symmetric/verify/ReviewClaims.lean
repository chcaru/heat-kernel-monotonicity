/-
Read these checks as proposed types for the results at the front of
ClassificationStatement.lean. The last three examples supply the compiled
constants directly. Lean must match the whole types by conversion, with
every argument exposed. The earlier checks also inspect the heat equation
and the list of factors. No facts about a particular manifold are imported
as hypotheses.
-/
import ClassificationStatement

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open PolarHeat PolarHeat.Riemann PolarHeat.Riemann.TensorIsometry
open PolarHeat.Riemann.ProductMetric PolarHeat.FlatBlocks

namespace Paper03Review
noncomputable section

section Tests
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

-- A full solution of the geodesic equation, minimizing on the unit interval.
private def shortest (γ : ℝ → X) : Prop :=
  ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ ∧
  (∀ c, let z := chartAt E (γ c) ∘ γ
        ∀ᶠ t in 𝓝 c, HasDerivAt z (deriv z t) t ∧
          HasDerivAt (deriv z)
            (-Geometry.Tensor.symbols (chartForm (γ c)) (z t) (deriv z t) (deriv z t)) t) ∧
  ∀ η : ℝ → X, η 0 = γ 0 → η 1 = γ 1 →
    ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 η (Set.Icc 0 1) →
      pathELength 𝓘(ℝ,E) γ 0 1 ≤ pathELength 𝓘(ℝ,E) η 0 1

variable (o : X) (u : ℝ → X → ℝ)

private def good (t : ℝ) : Prop :=
  0 < t ∧ ∀ γ : ℝ → X, γ 0 = o → shortest E γ →
    AntitoneOn (fun s => u t (γ s)) (Set.Icc 0 1)

-- The order of the four clauses matches Theorem 1.1. The last conjunct
-- is Theorem 12.1 when P is membership in the product list.
private def classification (P : Prop) : Prop :=
  List.TFAE [
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, good E o u (t n),
    ∀ t, 0 < t → ∀ γ : ℝ → X, γ 0 = o → shortest E γ → γ 1 ≠ o →
      StrictAntiOn (fun s => u t (γ s)) (Set.Icc 0 1),
    P,
    ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, good E o u (t n)] ∧
  (¬P → {t | good E o u t}.Finite)

-- Theorems 1.2 and 1.3 use one geodesic for all t beyond a threshold.
private def fixed : Prop :=
  ∃ γ : ℝ → X, γ 0 = o ∧ shortest E γ ∧ γ 1 ≠ o ∧
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, ∀ᶠ s in 𝓝 (1 : ℝ),
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => u t (γ a)) d s

private def bad (t : ℝ) : Prop :=
  ∃ γ : ℝ → X, γ 0 = o ∧ shortest E γ ∧ γ 1 ≠ o ∧
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ s ∈ Set.Ioo a b,
      ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun z => u t (γ z)) d s

-- Check the source equation in both directions, including all fields of
-- the record. Only the four conditions displayed here are needed.
variable [IsManifold 𝓘(ℝ,E) ∞ X] [MeasurableSpace X]

example (D : Levi.Connection E X) (μ : Measure X) :
    Levi.PointHeat D μ o u ↔
      ContinuousOn (Function.uncurry u) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∀ t, 0 < t → ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 (u t)) ∧
      (∀ t, 0 < t → ∀ (x : X) {ι : Type} [Fintype ι]
        (e : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) x)),
          HasDerivAt (fun s => u s x) (∑ i, Levi.hessian D (u t) x (e i) (e i)) t) ∧
      (∀ f : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
        Tendsto (fun t => ∫ y, u t y * f y ∂μ) (𝓝[>] 0) (𝓝 (f o))) :=
  ⟨fun h => ⟨h.continuous, h.twice, h.equation, h.initial⟩,
   fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

-- Choose the norms of the tangent fibers explicitly, since the chart model
-- and its tangent spaces need not carry the same inner product.
example (D : Levi.Connection E X) :
    Levi.IsLevi D ↔ D.torsion = 0 ∧
      @CovariantDerivative.IsMetricCompatible E _ _ E _ 𝓘(ℝ,E) X _ _ E _ _
        (TangentSpace 𝓘(ℝ,E)) _
        (fun x : X => inferInstanceAs (NormedAddCommGroup (TangentSpace 𝓘(ℝ,E) x)))
        (fun x : X => inferInstanceAs (InnerProductSpace ℝ (TangentSpace 𝓘(ℝ,E) x)))
        _ D _ _ _ _ := Iff.rfl

end Tests

section VolumeChecks
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [MeasurableSpace X]

-- In both conventions the density is the square root of the Gram determinant.
private def jacobian (x : X) (z : E) : ℝ :=
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z
  let b := stdOrthonormalBasis ℝ E
  let G : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun i j => ⟪D (b i), D (b j)⟫
  Real.sqrt G.det

example (μ : Measure X) : Volume.Raw E μ ↔
    ∀ x (s : Set X), MeasurableSet s → s ⊆ (chartAt E x).source →
      letI := borel E
      letI : BorelSpace E := ⟨rfl⟩
      let e := chartAt E x
      μ s = ((volume.withDensity fun z => ENNReal.ofReal (jacobian E x z)).restrict
        e.target).map e.symm s := Iff.rfl

example (μ : Measure X) : ProbabilityVolume E μ ↔
    letI := borel E
    letI : BorelSpace E := ⟨rfl⟩
    IsProbabilityMeasure μ ∧ ∃ c > (0:ℝ), ∀ x : X, ∀ s : Set E, IsOpen s →
      s ⊆ (chartAt E x).target →
      μ ((chartAt E x).symm '' s) =
        ∫⁻ z in s, ENNReal.ofReal (c * jacobian E x z) ∂(Measure.addHaar : Measure E) :=
  Iff.rfl

-- Check the chart equation used by the separate arbitrary-lattice entry.
example (μ : Measure X) (o : X) (u : ℝ → X → ℝ) :
    DeltaSolution E μ o u ↔
      ContinuousOn (Function.uncurry u) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∀ t, 0 < t → Twice E (u t)) ∧
      (∀ t, 0 < t → ∀ x, HasDerivAt (fun s => u s x) (laplacian E (u t) x) t) ∧
      (∀ f : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
        Tendsto (fun t => ∫ x, u t x * f x ∂μ) (𝓝[>] 0) (𝓝 (f o))) :=
  ⟨fun h => ⟨h.continuous, h.twice, h.equation, h.initial⟩,
   fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

end VolumeChecks

section Models
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

-- The classification of tori. Every summand is a copy of the integer
-- line, the sum-zero lattice in three coordinates or the even-sum
-- lattice in four. The scale may be chosen independently.
private def oneBlock (L : Submodule ℤ W) : Prop :=
  (∃ v : W, v ≠ 0 ∧ ∀ x, x ∈ L ↔ ∃ n : ℤ, n • v = x) ∨
  (∃ b : Fin 3 → W, ∃ c > (0 : ℝ),
    (∀ x : Fin 3 → ℝ, ∑ i, x i = 0 → ‖∑ i, x i • b i‖^2 = c * ∑ i, x i ^ 2) ∧
    ∀ w, w ∈ L ↔ ∃ z : Fin 3 → ℤ, ∑ i, z i = 0 ∧ ∑ i, z i • b i = w) ∨
  (∃ b : Fin 4 → W, ∃ c > (0 : ℝ),
    (∀ i j, ⟪b i,b j⟫ = if i = j then c else 0) ∧
    ∀ w, w ∈ L ↔ ∃ z : Fin 4 → ℤ, Even (∑ i, z i) ∧ ∑ i, z i • b i = w)

private def flatList (L : Submodule ℤ W) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (B : ι → Submodule ℤ W),
    (∀ i, oneBlock (B i)) ∧
    (∀ i j, i ≠ j → ∀ v ∈ B i, ∀ w ∈ B j, ⟪v,w⟫ = 0) ∧ L = ⨆ i, B i

example (L : Submodule ℤ W) : StandardSum L ↔ flatList L := Iff.rfl

-- Check the five tests of Table 1. In a signed row v is the first
-- coordinate root, so membership of v and 2v distinguishes B, C, BC and D.
variable {S : Set W} (L : Submodule ℤ W) (d : ℕ)

example (k : Dynkin.Shape S) :
    k.Listed L d ↔
      match k with
      | .low _ | .four .. => True
      | .simplex (m:=m) .. => m = 4 ∧ d = 2
      | .signed (n:=n) (ρ:=r) (p:=p) .. =>
        let v := r⁻¹ • p 0
        n+1 = 2 ∨ (n+1 = 4 ∧ v ∉ S ∧ (2:ℝ) • v ∉ S) ∨
          (v ∈ S ∧ (2:ℝ) • v ∈ S) ∨ L = Submodule.span ℤ (Set.range p)
      | .exceptional .. => False := by
  cases k <;> exact Iff.rfl

example (r : ℝ) (a b : Round.Pair W) :
    Round.cost r a b = (r * Real.arccos ⟪a.1.val,b.1.val⟫)^2 +
      (r * Real.arccos ⟪a.2.val,b.2.val⟫)^2 := rfl

example (a : Round.Pair W) :
    (Round.anti a).1.val = -a.1.val ∧ (Round.anti a).2.val = -a.2.val := ⟨rfl,rfl⟩

end Models

section Geometry
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type) [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

-- Compact type and irreducibility refer to an actual Riemannian cover.
private def irreducible : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y) (_ : SimplyConnectedSpace Y)
    (_ : Nontrivial Y) (_ : ChartedSpace E Y) (_ : IsManifold 𝓘(ℝ,E) ∞ Y)
    (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
    (_ : IsRiemannianManifold 𝓘(ℝ,E) Y)
    (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y))
    (p : Y → X), Function.Surjective p ∧ IsCoveringMap p ∧ TangentIsometry E p ∧
      ¬ SmoothSplit E Y

example {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)] (p : Y → X) :
    TangentIsometry E p ↔ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p ∧
      ∀ (y : Y) (v : TangentSpace 𝓘(ℝ,E) y), ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y v‖ = ‖v‖ :=
  ⟨fun h => ⟨h.smooth, h.speed⟩, fun h => ⟨h.1, h.2⟩⟩

-- Product isometry means a diffeomorphism pulling the sum tensor back to g.
example {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, ChartedSpace (F i) (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]
    (e : X ≃ ∀ i, Y i) :
    Splits (E:=E) (F:=F) e ↔
      ContMDiff 𝓘(ℝ,E) (ModelWithCorners.pi fun i => 𝓘(ℝ,F i)) ∞ e ∧
      ContMDiff (ModelWithCorners.pi fun i => 𝓘(ℝ,F i)) 𝓘(ℝ,E) ∞ e.symm ∧
      ∀ (x : X) (v w : TangentSpace 𝓘(ℝ,E) x), ⟪v,w⟫ =
        ∑ i, ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun y => e y i) x v,
              mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun y => e y i) x w⟫ :=
  ⟨fun h => ⟨h.forward, h.backward, h.tensor⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

-- The product list, including the quotient by simultaneous antipodes.
private def factor : Prop :=
  (∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
    (_ : FiniteDimensional ℝ W) (L : Submodule ℤ W) (_ : DiscreteTopology L)
    (_ : IsZLattice ℝ L), oneBlock L ∧ Nonempty (X ≃ᵢ Flat L)) ∨
  (∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
    (_ : FiniteDimensional ℝ W), 3 ≤ Module.finrank ℝ W ∧
      ∃ r > (0 : ℝ), ∃ p : Round.Pair W → X, Function.Surjective p ∧
        ∀ a b, dist (p a) (p b)^2 =
          min (Round.cost r a b) (Round.cost r a (Round.anti b))) ∨
  (irreducible E X ∧ RootTable E X)

private def listed : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Type) (_ : ∀ i, MetricSpace (Y i))
    (F : ι → Type) (_ : ∀ i, NormedAddCommGroup (F i)) (_ : ∀ i, InnerProductSpace ℝ (F i))
    (_ : ∀ i, FiniteDimensional ℝ (F i)) (_ : ∀ i, ChartedSpace (F i) (Y i))
    (_ : ∀ i, IsManifold 𝓘(ℝ,F i) ∞ (Y i))
    (_ : ∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (_ : ∀ i, IsRiemannianManifold 𝓘(ℝ,F i) (Y i))
    (_ : ∀ i, IsContMDiffRiemannianBundle 𝓘(ℝ,F i) ∞ (F i)
      (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y))
    (e : X ≃ ∀ i, Y i), Splits (E:=E) (F:=F) e ∧ ∀ i, factor (F i) (Y i)

example : RootList E X ↔ listed E X := Iff.rfl

end Geometry

section Coordinates
variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

-- Roots use the curvature operator. A period closes up in unit time.
example (x : X) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) :
    FlatAxes E x A ↔ (∀ z, z ∈ A.range ↔ ∀ v, curvatureAt E x z (A v) (A v) = 0) :=
  Iff.rfl

example (x : X) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x) (a : W) :
    a ∈ restrictedRoots E x A ↔
      a ≠ 0 ∧ ∃ z : TangentSpace 𝓘(ℝ,E) x,
        (∀ u v, curvatureAt E x z (A v) (A u) =
          (Real.pi*⟪a,u⟫ * (Real.pi*⟪a,v⟫)) • z) ∧ z ≠ 0 := Iff.rfl

example (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    Endpoint E x v x ↔ ∃ γ : ℝ → X, Affine.GeodesicEquation E γ ∧ γ 0 = x ∧
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ 0 1 = v ∧ γ 1 = x := Iff.rfl

example : RootTable E X ↔
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (x : X) (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x)
      (L : Submodule ℤ W) (k : Dynkin.Shape (restrictedRoots E x A)),
      FlatAxes E x A ∧ (∀ v, v ∈ L ↔ Endpoint E x (A v) x) ∧
        k.Listed L (Nat.card (FundamentalGroup X x)) := Iff.rfl

end Coordinates

-- The input is a family of ordinary point symmetries.
private def symmetry (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] : Prop :=
  ∀ x : X, ∃ f : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) X X ∞, f x = x ∧
    (∀ y, ∀ v w : TangentSpace 𝓘(ℝ,E) y,
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f y v, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f y w⟫ = ⟪v,w⟫) ∧
    ∀ v : TangentSpace 𝓘(ℝ,E) x, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f x v = -v

private def conclusion (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : Type) [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] (volumeLaw : Measure X → Prop) : Prop :=
  -- Existence and uniqueness, before quantifying over all solutions.
  ((∃ D : Levi.Connection E X, Levi.IsLevi D) ∧
   ∃ (μ : Measure X) (K : ℝ → X → X → ℝ), volumeLaw μ ∧
     (∀ t, 0 < t → ∀ x y, 0 < K t x y) ∧
     (∀ D : Levi.Connection E X, Levi.IsLevi D → ∀ o, Levi.PointHeat D μ o (fun t => K t o)) ∧
     (∀ (D : Levi.Connection E X) (ν : Measure X) (o : X) (u : ℝ → X → ℝ),
       Levi.IsLevi D → volumeLaw ν → Levi.PointHeat D ν o u →
         ν = μ ∧ ∀ t, 0 < t → u t = K t o)) ∧
  -- The distance, flats through every direction, Table 1 and covering degree.
  (∀ x y : X, edist x y = riemannianEDist 𝓘(ℝ,E) x y) ∧
  (∀ (x : X) (z : TangentSpace 𝓘(ℝ,E) x),
    ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x), z ∈ F ∧ FlatAxes E x F.subtypeₗᵢ) ∧
  (irreducible E X →
    (∀ (x : X) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
        (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x), FlatAxes E x A →
      Nonempty (Dynkin.Shape (restrictedRoots E x A)) ∧
        ∃! L : Submodule ℤ W, ∀ v, v ∈ L ↔ Endpoint E x (A v) x) ∧
    (∀ (x : X) {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z] {p : Z → X},
      Function.Surjective p → IsCoveringMap p → ∀ z : X, Finite {y // p y = z} ∧
        Nat.card {y // p y = z} = Nat.card (FundamentalGroup X x))) ∧
  -- All solutions, all poles. A fixed segment is asserted on the two
  -- specified classes, a rising interval at every bad time in general.
  (∀ (D : Levi.Connection E X) (μ : Measure X) (o : X) (u : ℝ → X → ℝ),
    Levi.IsLevi D → volumeLaw μ → Levi.PointHeat D μ o u →
    classification E o u (listed E X) ∧
    (∀ t, 0 < t → ¬good E o u t → bad E o u t) ∧
    (irreducible E X → ¬listed E X → fixed E o u) ∧
    (irreducible E X →
      ∀ (x : X) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
        (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x), FlatAxes E x A →
      ∀ L : Submodule ℤ W, (∀ v, v ∈ L ↔ Endpoint E x (A v) x) →
      ∀ k : Dynkin.Shape (restrictedRoots E x A),
        let P := k.Listed L (Nat.card (FundamentalGroup X x))
        classification E o u P ∧ (¬P → fixed E o u)) ∧
    (∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
      {L : Submodule ℤ W} [DiscreteTopology L] [IsZLattice ℝ L],
      X ≃ᵢ Flat L → classification E o u (flatList L) ∧ (¬flatList L → fixed E o u)))

example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)],
    symmetry E X →
    letI := intrinsic E X
    letI := borel X
    conclusion E X (ProbabilityVolume E) :=
  @ClassificationStatement.from_roots

example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)],
    symmetry E X →
    letI := intrinsic E X
    letI := borel X
    conclusion E X (Volume.Raw E) :=
  @ClassificationStatement.from_volume

example : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
    ∃ (_ : ChartedSpace E (Flat L)) (_ : IsManifold 𝓘(ℝ,E) ∞ (Flat L))
      (_ : RiemannianBundle (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : Flat L => TangentSpace 𝓘(ℝ,E) x)),
      IsRiemannianManifold 𝓘(ℝ,E) (Flat L) ∧ symmetry E (Flat L) ∧
      ∀ o : Flat L, letI := borel (Flat L)
        (∃ (μ : Measure (Flat L)) (u : ℝ → Flat L → ℝ),
          ProbabilityVolume E μ ∧ DeltaSolution E μ o u) ∧
        ∀ (μ : Measure (Flat L)) (u : ℝ → Flat L → ℝ),
          ProbabilityVolume E μ → DeltaSolution E μ o u →
            classification E o u (flatList L) ∧ (¬flatList L → fixed E o u) :=
  @ClassificationStatement.from_lattice

end
end Paper03Review
