/-
Reader statements for paper 03. Start with from_roots and from_lattice.
The conditional reductions are kept separately
for readers following the stages of the proof.
-/
import PolarHeat

open PolarHeat PolarHeat.PDE Filter
open scoped Topology

namespace ClassificationStatement

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Type} [MetricSpace X]

/-- Positive times at which the kernel is nonincreasing on every shortest segment. -/
def goodTimes (K : ℝ → X → X → ℝ) := {t | 0 < t ∧
  ∀ γ : ℝ → X, (∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
    dist (γ a) (γ b) = |a-b| * dist (γ 0) (γ 1)) →
    AntitoneOn (fun u => K t (γ 0) (γ u)) (Set.Icc (0:ℝ) 1)}

def strict (K : ℝ → X → X → ℝ) :=
  ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, Segment γ → 0 < dist (γ 0) (γ 1) →
    StrictAntiOn (fun s => K t (γ 0) (γ s)) (Set.Icc (0:ℝ) 1)

/-- The same segment works for every sufficiently large t. -/
def rise (K : ℝ → X → X → ℝ) :=
  ∃ γ : ℝ → X, Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧ ∀ᶠ t in atTop,
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun s => K t (γ 0) (γ s)) d 1

theorem torus (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    (∃ K, Canonical (X := Flat L) K) ∧ ∀ K, Canonical (X := Flat L) K →
      List.TFAE [¬BddAbove (goodTimes K), (goodTimes K).Infinite, FlatList L, strict K] ∧
      (¬FlatList L → (goodTimes K).Finite ∧ rise K) := by
  obtain ⟨e,h⟩ := flat_complete L
  exact ⟨e,fun K hk => ⟨(h K hk).1,fun hn =>
    ⟨((h K hk).2 hn).finite,((h K hk).2 hn).rise⟩⟩⟩

/-- Theorem 1.3 with intrinsic Riemannian distance and the classical heat equation.
See PaperClaims for the quantification over all isometric symmetric realizations,
including existence, and PaperQuantifiers for the complete geodesic. -/
theorem torus_classical (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    Riemann.TorusClaim V L := Riemann.torus_all L

section Tensor
open Bundle Manifold Riemann Riemann.TensorIsometry Riemann.ProductMetric FlatBlocks
open scoped Manifold ContDiff RealInnerProductSpace

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace V Y] [IsManifold 𝓘(ℝ,V) ∞ Y]
    [RiemannianBundle (fun x : Y => TangentSpace 𝓘(ℝ,V) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : Y => TangentSpace 𝓘(ℝ,V) x)]

/-- Theorems 1.1–1.3 and 12.1. Only a smooth tensor and global point
symmetries are supplied. We obtain the intrinsic distance, existence and
uniqueness at every positive time for the ordinary point-source heat
equation, and all four conclusions. The table reads the set of curvature
roots without any multiplicities. See also from_lattice for the construction
from an arbitrary Euclidean lattice without a given manifold. -/
theorem from_roots (r : ∀ x : Y, ∃ f : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) Y Y ∞, f x = x ∧
    (∀ y, ∀ v w : TangentSpace 𝓘(ℝ,V) y,
      ⟪mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f y v,mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f y w⟫ = ⟪v,w⟫) ∧
    ∀ v : TangentSpace 𝓘(ℝ,V) x, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f x v = -v) :
    letI := intrinsic V Y
    letI := borel Y
    ((∃ C : Levi.Connection V Y, Levi.IsLevi C) ∧
     ∃ (μ : MeasureTheory.Measure Y) (K : ℝ → Y → Y → ℝ), ProbabilityVolume V μ ∧
       (∀ t, 0 < t → ∀ x y, 0 < K t x y) ∧
       (∀ C : Levi.Connection V Y, Levi.IsLevi C → ∀ o, Levi.PointHeat C μ o (fun t => K t o)) ∧
       (∀ (C : Levi.Connection V Y) (ν : MeasureTheory.Measure Y) (o : Y) (u : ℝ → Y → ℝ),
         Levi.IsLevi C → ProbabilityVolume V ν → Levi.PointHeat C ν o u →
           ν = μ ∧ ∀ t, 0 < t → u t = K t o)) ∧
    (∀ x y : Y, edist x y = riemannianEDist 𝓘(ℝ,V) x y) ∧
    (∀ (x : Y) (z : TangentSpace 𝓘(ℝ,V) x),
      ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,V) x), z ∈ F ∧ FlatAxes V x F.subtypeₗᵢ) ∧
    (CoverCriterion.CompactIrreducible V Y →
      (∀ (x : Y) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
          (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x), FlatAxes V x A →
        Nonempty (Dynkin.Shape (restrictedRoots V x A)) ∧
          ∃! L : Submodule ℤ W, ∀ v, v ∈ L ↔ Endpoint V x (A v) x) ∧
      (∀ (x : Y) {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z] {p : Z → Y},
        Function.Surjective p → IsCoveringMap p → ∀ z : Y, Finite {y // p y = z} ∧
          Nat.card {y // p y = z} = Nat.card (FundamentalGroup Y x))) ∧
    (∀ (C : Levi.Connection V Y) (μ : MeasureTheory.Measure Y) (o : Y) (u : ℝ → Y → ℝ),
       Levi.IsLevi C → ProbabilityVolume V μ → Levi.PointHeat C μ o u →
       Affine.Classification V o u (RootList V Y) ∧
       (∀ t, 0 < t → ¬Affine.Good V o u t → Affine.BadArc V o u t) ∧
       (CoverCriterion.CompactIrreducible V Y → ¬RootList V Y → Affine.Fixed V o u) ∧
       (CoverCriterion.CompactIrreducible V Y →
         ∀ (x : Y) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
           (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x), FlatAxes V x A →
         ∀ L : Submodule ℤ W, (∀ v, v ∈ L ↔ Endpoint V x (A v) x) →
         ∀ k : Dynkin.Shape (restrictedRoots V x A),
           let P := k.Listed L (Nat.card (FundamentalGroup Y x))
           Affine.Classification V o u P ∧ (¬P → Affine.Fixed V o u)) ∧
       (∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
         {L : Submodule ℤ W} [DiscreteTopology L] [IsZLattice ℝ L],
         Y ≃ᵢ Flat L → Affine.Classification V o u (StandardSum L) ∧
           (¬StandardSum L → Affine.Fixed V o u))) :=
  ⟨unique_source r,root_order r⟩

/-- The same classification for the kernel density relative to the ordinary
Riemannian volume. The initial value in this convention is still the unit
mass at the pole. See ordinary_kernel for the change of normalization. -/
theorem from_volume (r : ∀ x : Y, ∃ f : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) Y Y ∞, f x = x ∧
    (∀ y, ∀ v w : TangentSpace 𝓘(ℝ,V) y,
      ⟪mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f y v,mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f y w⟫ = ⟪v,w⟫) ∧
    ∀ v : TangentSpace 𝓘(ℝ,V) x, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f x v = -v) :
    letI := intrinsic V Y
    letI := borel Y
    ((∃ C : Levi.Connection V Y, Levi.IsLevi C) ∧
     ∃ (μ : MeasureTheory.Measure Y) (K : ℝ → Y → Y → ℝ), Volume.Raw V μ ∧
       (∀ t, 0 < t → ∀ x y, 0 < K t x y) ∧
       (∀ C : Levi.Connection V Y, Levi.IsLevi C → ∀ o, Levi.PointHeat C μ o (fun t => K t o)) ∧
       (∀ (C : Levi.Connection V Y) (ν : MeasureTheory.Measure Y) (o : Y) (u : ℝ → Y → ℝ),
         Levi.IsLevi C → Volume.Raw V ν → Levi.PointHeat C ν o u →
           ν = μ ∧ ∀ t, 0 < t → u t = K t o)) ∧
    (∀ x y : Y, edist x y = riemannianEDist 𝓘(ℝ,V) x y) ∧
    (∀ (x : Y) (z : TangentSpace 𝓘(ℝ,V) x),
      ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,V) x), z ∈ F ∧ FlatAxes V x F.subtypeₗᵢ) ∧
    (CoverCriterion.CompactIrreducible V Y →
      (∀ (x : Y) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
          (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x), FlatAxes V x A →
        Nonempty (Dynkin.Shape (restrictedRoots V x A)) ∧
          ∃! L : Submodule ℤ W, ∀ v, v ∈ L ↔ Endpoint V x (A v) x) ∧
      (∀ (x : Y) {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z] {p : Z → Y},
        Function.Surjective p → IsCoveringMap p → ∀ z : Y, Finite {y // p y = z} ∧
          Nat.card {y // p y = z} = Nat.card (FundamentalGroup Y x))) ∧
    (∀ (C : Levi.Connection V Y) (μ : MeasureTheory.Measure Y) (o : Y) (u : ℝ → Y → ℝ),
       Levi.IsLevi C → Volume.Raw V μ → Levi.PointHeat C μ o u →
       Affine.Classification V o u (RootList V Y) ∧
       (∀ t, 0 < t → ¬Affine.Good V o u t → Affine.BadArc V o u t) ∧
       (CoverCriterion.CompactIrreducible V Y → ¬RootList V Y → Affine.Fixed V o u) ∧
       (CoverCriterion.CompactIrreducible V Y →
         ∀ (x : Y) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
           (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x), FlatAxes V x A →
         ∀ L : Submodule ℤ W, (∀ v, v ∈ L ↔ Endpoint V x (A v) x) →
         ∀ k : Dynkin.Shape (restrictedRoots V x A),
           let P := k.Listed L (Nat.card (FundamentalGroup Y x))
           Affine.Classification V o u P ∧ (¬P → Affine.Fixed V o u)) ∧
       (∀ {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
         {L : Submodule ℤ W} [DiscreteTopology L] [IsZLattice ℝ L],
         Y ≃ᵢ Flat L → Affine.Classification V o u (StandardSum L) ∧
           (¬StandardSum L → Affine.Fixed V o u))) :=
  ⟨ordinary_source r,volume_order r⟩

/-- Theorems 1.1, 1.2 and 12.1. Use the Levi-Civita curvature to read off
restricted roots, and returning geodesics to read off periods. In the irreducible
compact case, every tangent vector at every pole belongs to a maximal flat.
Every isometric parametrization of such a flat has roots and a Cartan entry, and every such entry works. -/
theorem from_curvature (r : ∀ x : Y, ∃ f : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) Y Y ∞, f x = x ∧
    (∀ y, ∀ v w : TangentSpace 𝓘(ℝ,V) y,
      ⟪mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f y v,mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f y w⟫ = ⟪v,w⟫) ∧
    ∀ v : TangentSpace 𝓘(ℝ,V) x, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f x v = -v)
    (o : Y) :
    letI := intrinsic V Y
    (∀ x y : Y, edist x y = riemannianEDist 𝓘(ℝ,V) x y) ∧
    ForSource V o (fun u => Affine.Classification V o u (CurvatureList V Y) ∧
      (CoverCriterion.CompactIrreducible V Y → ¬CurvatureList V Y → Affine.Fixed V o u)) ∧
    (CoverCriterion.CompactIrreducible V Y →
    (∀ (x : Y) (z : TangentSpace 𝓘(ℝ,V) x),
      ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,V) x), z ∈ F ∧ FlatAxes V x F.subtypeₗᵢ) ∧
    (∀ (x : Y) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        (A : F →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x), FlatAxes V x A →
      ∃ (ι : Type) (_ : Fintype ι) (Q : ι → PDE.Factor F) (L : Submodule ℤ F),
        CurvatureData V x A Q L ∧ Nonempty (Cartan Q)) ∧
    ForSource V o (fun u =>
      ∀ (x : Y) {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
        (A : F →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x)
        {ι : Type} [Fintype ι] {Q : ι → PDE.Factor F} {L : Submodule ℤ F},
        CurvatureData V x A Q L → Nonempty (Cartan Q) ∧
          ∀ c : Cartan Q, Affine.Classification V o u (c.Listed L) ∧
            (¬c.Listed L → Affine.Fixed V o u))) :=
  TensorIsometry.curvature_order r o

/-- Theorems 1.1, 1.2 and 12.1. Only a smooth metric tensor and the point
symmetries are supplied. The distance and heat evolution are constructed. -/
theorem from_tensor (r : ∀ x : Y, ∃ f : Diffeomorph 𝓘(ℝ,V) 𝓘(ℝ,V) Y Y ∞, f x = x ∧
    (∀ y, ∀ v w : TangentSpace 𝓘(ℝ,V) y,
      ⟪mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f y v,mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f y w⟫ = ⟪v,w⟫) ∧
    ∀ v : TangentSpace 𝓘(ℝ,V) x, mfderiv 𝓘(ℝ,V) 𝓘(ℝ,V) f x v = -v)
    (o : Y) :
    letI := intrinsic V Y
    (∀ x y : Y, edist x y = riemannianEDist 𝓘(ℝ,V) x y) ∧
    ForSource V o (fun u => Affine.Classification V o u (ProductList V Y) ∧
      (CoverCriterion.CompactIrreducible V Y → ¬ProductList V Y → Affine.Fixed V o u)) ∧
    (CoverCriterion.CompactIrreducible V Y → HasCoordinates V Y ∧
      ForSource V o (fun u =>
        ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
          {ι : Type} [Fintype ι] {Q : ι → PDE.Factor F} {L : Submodule ℤ F},
          Restricted V Y Q L → ∀ c : Cartan Q, Affine.Classification V o u (c.Listed L) ∧
            (¬c.Listed L → Affine.Fixed V o u))) :=
  TensorIsometry.manifold_order r o

/-- Theorem 1.3 on the metric quotient by a full lattice, including construction
of a smooth Riemannian realization with exactly the quotient distance. -/
theorem from_lattice (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (_ : ChartedSpace V (Flat L)) (_ : IsManifold 𝓘(ℝ,V) ∞ (Flat L))
      (_ : RiemannianBundle (fun x : Flat L => TangentSpace 𝓘(ℝ,V) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : Flat L => TangentSpace 𝓘(ℝ,V) x)),
      IsRiemannianManifold 𝓘(ℝ,V) (Flat L) ∧ Symmetries V (Flat L) ∧
        ∀ o : Flat L, ForSource V o (fun u => Affine.Classification V o u (StandardSum L) ∧
          (¬StandardSum L → Affine.Fixed V o u)) :=
  TensorIsometry.lattice_order L

open MeasureTheory Riemann.Levi

/-- Existence and uniqueness used in the two general compact manifold tests.
Here no assumption on the isometry group is needed. -/
theorem compact_kernel :
    letI := intrinsic V Y
    letI := borel Y
    (∃ C : Connection V Y, IsLevi C) ∧
    ∃ (μ : Measure Y) (K : ℝ → Y → Y → ℝ), HeatKernel V μ K ∧
      (∀ t, 0 < t → ∀ x y, 0 < K t x y) ∧
      (∀ C : Connection V Y, IsLevi C → ∀ o, PointHeat C μ o (fun t => K t o)) ∧
      (∀ (C : Connection V Y) (ν : Measure Y) (o : Y) (u : ℝ → Y → ℝ),
        IsLevi C → ProbabilityVolume V ν → PointHeat C ν o u →
          ν = μ ∧ ∀ t, 0 < t → u t = K t o) :=
  compact_source

/-- Sections 2 and 9 in the point-source formulation. The last limit is
given both for metric segments and for smooth geodesics of least length. -/
theorem compact_tests :
    letI := intrinsic V Y
    letI := borel Y
    ∀ {C : Connection V Y} {μ : Measure Y} {K : ℝ → Y → Y → ℝ},
    IsLevi C → ProbabilityVolume V μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    (∀ {J : Type} [Fintype J] (c : J → ℝ) (p q : J → TestJet V Y),
    let f := fun t => ∑ i, c i * (p i).mixed (q i) (K t)
    AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
    (((∃ᶠ t in atTop, f t = 0) ∨ ∃ b : ℝ, 0 < b ∧ ∃ᶠ t in 𝓝[≠] b, f t = 0) →
      ∀ t, 0 < t → f t = 0) ∧
    ((¬ ∀ t, 0 < t → f t = 0) → (∀ᶠ t in atTop, f t < 0) ∨ ∀ᶠ t in atTop, 0 < f t)) ∧
    (∀ (a : Y) (c : ℝ → Y) (B : ℝ)
    (_ : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) c 0)
    (_ : HasDerivAt (fun u => dist a (c u)^2/2) B 0),
    Tendsto (fun t : ℝ => 2*t*deriv (fun u => Real.log (K t a (c u))) 0)
      (𝓝[>] 0) (𝓝 (-B))) ∧
    (∀ (a y : Y)
    (_ : {f : Set.Icc (0:ℝ) 1 → Y | ∃ γ : ℝ → Y,
      Segment γ ∧ γ 0 = a ∧ γ 1 = y ∧ f = fun t : Set.Icc (0:ℝ) 1 => γ t}.Infinite),
    Tendsto (fun t : ℝ => t^((Module.finrank ℝ V:ℝ)/2) *
      Real.exp (dist a y^2/(4*t)) * K t a y) (𝓝[>] 0) atTop) ∧
    (∀ (a y : Y)
    (_ : {f : Set.Icc (0:ℝ) 1 → Y | ∃ γ : ℝ → Y,
      Affine.Minimizing V γ ∧ γ 0 = a ∧ γ 1 = y ∧ f = fun t : Set.Icc (0:ℝ) 1 => γ t}.Infinite),
    Tendsto (fun t : ℝ => t^((Module.finrank ℝ V:ℝ)/2) *
      Real.exp (dist a y^2/(4*t)) * K t a y) (𝓝[>] 0) atTop) :=
  TensorIsometry.compact_tests

open Real Module Deck ClassicalType

/-- Lemma 11.1. Give only the smooth Riemannian tensor and the point symmetries.
The coordinates and roots exist, and the estimates hold for every such choice.
Use compact_kernel for existence of the stated source at any pole. -/
theorem from_face (r : Symmetries V Y) :
    letI := intrinsic V Y
    letI := borel Y
    (∀ (x : Y) (z : TangentSpace 𝓘(ℝ,V) x),
      ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,V) x), z ∈ F ∧ FlatAxes V x F.subtypeₗᵢ) ∧
    (∀ (x : Y) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
        (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x),
      (∃! P : W → Y, ∀ v, Endpoint V x (A v) (P v)) ∧
      (FlatAxes V x A → ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Factor W) (Λ : Submodule ℤ W),
        CurvatureData V x A Q Λ)) ∧
    ∀ (x : Y) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x) {ι : Type} [Fintype ι]
      {Q : ι → Factor W} {Λ : Submodule ℤ W} {P : W → Y},
    CurvatureData V x A Q Λ → (∀ v, Endpoint V x (A v) (P v)) →
    ∀ (D : Connection V Y) (μ : Measure Y) (u : ℝ → Y → ℝ),
    IsLevi D → ProbabilityVolume V μ → PointHeat D μ x u →
    let G := fun t y => u t (P y)
    (∃ c : ℝ, 0 < c ∧
    Tendsto (fun t => t^((finrank ℝ V : ℝ)/2) * u t x)
      (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    ∀ S : Set W, IsCompact S → (∀ y ∈ S, InCell Λ y ∧ Single Λ y) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ S,
      G t y = c * t ^ (-(finrank ℝ V : ℝ)/2) * exp (-‖y‖^2 / (4*t)) * amp Q y *
        (1 + t * correction Q G y + offError Q G t y) ∧
      ContDiffAt ℝ ∞ (correction Q G) y ∧ ContDiffAt ℝ 2 (offError Q G t) y ∧
      |offError Q G t y| + ‖fderiv ℝ (offError Q G t) y‖ +
        ‖fderiv ℝ (fderiv ℝ (offError Q G t)) y‖ ≤ C * t^2) ∧
    (SimplyConnectedSpace Y → ∀ (a d : W) (γ : ι → W),
    (∀ i, γ i = (Q i).a ∨ γ i = -(Q i).a) → (∀ i, ⟪γ i,a⟫ ∈ Set.Icc (0:ℝ) 1) →
    (∀ i, ⟪γ i,a⟫ = 0 ∨ ⟪γ i,a⟫ = 1 → ⟪γ i,d⟫ = 0) →
    let S₁ := Finset.univ.filter (fun i => ⟪γ i,a⟫ = 1)
    let M₁ := ∑ i ∈ S₁, (Q i).m
    let g := fun z => log (∏ i ∈ Finset.univ.filter (fun i => ⟪γ i,a⟫ ≠ 0),
        ⟪γ i,z⟫ ^ ((Q i).m/2))
    let A₀ := fun z => ∏ i ∈ Finset.univ.filter (fun i => 0 < ⟪γ i,a⟫ ∧ ⟪γ i,a⟫ < 1),
      (π * ⟪γ i,z⟫ / sin (π * ⟪γ i,z⟫)) ^ ((Q i).m/2)
    ∃ (c C δ τ ℓ : ℝ) (b : ℝ → ℝ) (H : ℝ → ℝ → ℝ), 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < τ ∧
      (∀ u : ℝ, |u| < δ → ContDiffAt ℝ ∞ b u ∧ ∀ t ∈ Set.Ioo (0:ℝ) τ,
        G t (a+u • d) = c * t^(-((finrank ℝ V : ℝ) + M₁)/2) * exp (-‖a+u • d‖^2/(4*t)) *
          A₀ (a+u • d) * (1 + t*b u + H t u) ∧
        ContDiffAt ℝ 1 (H t) u ∧ |H t u| ≤ C*t^2 ∧ |deriv (H t) u| ≤ C*t^2) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (fun u : ℝ => correction Q G
        ((1-ε) • (a+u • d))) 0) ∧
      Tendsto (fun ε : ℝ => deriv (fun u : ℝ => correction Q G ((1-ε) • (a+u • d))) 0)
        (𝓝[>] 0) (𝓝 ℓ) ∧
      deriv b 0 = ℓ - ∑ i ∈ S₁, (Q i).m * fderiv ℝ (fderiv ℝ g) a (γ i) d) :=
  face_order r

open Stratum

/-- Section 12 in any B₃ frame with short multiplicity two, long
multiplicity one and squared coordinate scale ρ. -/
theorem from_cancellation (r : Symmetries V Y) :
    letI := intrinsic V Y
    letI := borel Y
    SimplyConnectedSpace Y →
    ∀ (x : Y) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (A : W →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x) {ι : Type} [Fintype ι]
      {Q : ι → Factor W} {Λ : Submodule ℤ W} {P : W → Y},
    CurvatureData V x A Q Λ → (∀ v, Endpoint V x (A v) (P v)) →
    ∀ (D : Connection V Y) (μ : Measure Y) (u : ℝ → Y → ℝ),
    IsLevi D → ProbabilityVolume V μ → PointHeat D μ x u →
    let G := fun t y => u t (P y)
    ∀ {ρ : ℝ} {f : Fin 3 → W}, Chart ρ f → Rows Q (rescale ρ ∘ f) 2 0 1 →
    let x := point f 1 2
    let d := direction f 1 2
    (∀ y, ClassicalType.Star Q y → Riemann.correction Q G y =
      14*π^2/ρ + transportSum Q y) ∧
    Line Q x d ∧ ampSlope Q x d = 0 ∧ Stratum.shift Q x d = 0 ∧
    (∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
      Expansion (fun t s => scaledFace Q G x d t s / (c * amp Q (x+s • d))) (fun _ => 1) b ∧
      deriv b 0 = (405/4 - 27*√3/4*π - 6*π^2) / ρ ∧ 0 < deriv b 0) ∧
    Tendsto (fun t => (fderiv ℝ (G t) x d / G t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 ((405/4 - 27*√3/4*π - 6*π^2) / ρ)) :=
  cancellation_order r

open ThreePlane
open scoped Matrix.Norms.Frobenius
attribute [local instance] RotationGroup.euclidean in
/-- A Riemannian realization exists at the normalization in the paper. -/
theorem oriented_unit :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : FiniteDimensional ℝ E) (X : Type) (_ : TopologicalSpace X) (_ : T2Space X)
      (_ : CompactSpace X) (_ : ConnectedSpace X)
      (_ : ChartedSpace E X) (_ : IsManifold 𝓘(ℝ,E) ∞ X)
      (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x))
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
        (fun x : X => TangentSpace 𝓘(ℝ,E) x)) (P : Ordered 2 → X),
      letI := TensorIsometry.intrinsic E X
      Framed (π^2) P :=
  unit_turn_model

attribute [local instance] RotationGroup.euclidean in
/-- The actual frame curve on oriented three-planes in eight dimensions.
The frame metric determines the calculation for any smooth realization. -/
theorem oriented_limit :
    letI := intrinsic V Y
    letI := borel Y
    ∀ (P : Ordered 2 → Y), Framed (π^2) P →
    ∀ (D : Connection V Y) (μ : Measure Y) (u : ℝ → Y → ℝ),
    IsLevi D → ProbabilityVolume V μ → PointHeat D μ (P (ordered 0)) u →
    let A := fun v : ℝ => P (ordered (ThreePlane.axes 2
      (fun i => π * if i = 0 then 2/3-v else 1/3+v)))
    let c := 405/4 - 27*√3/4*π - 6*π^2
    0 < c ∧
      Tendsto (fun t => deriv (fun v : ℝ => log (u t (A v))) 0 / t) (𝓝[>] (0:ℝ)) (𝓝 c) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < deriv (fun v : ℝ => log (u t (A v))) 0 :=
  grassmannian_slope

end Tensor

section CompactWithComponents
open Bundle Manifold MeasureTheory Riemann Riemann.Levi Riemann.Components
open scoped Manifold ContDiff RealInnerProductSpace

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace V Y]
    [RiemannianBundle (fun x : Y => TangentSpace 𝓘(ℝ,V) x)]
    [IsManifold 𝓘(ℝ,V) ∞ Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : Y => TangentSpace 𝓘(ℝ,V) x)]

/-- No connectedness assumption. The auxiliary compatible metric is for topology only.
The source law uses the trace of the covariant Hessian. -/
theorem component_kernel [Nonempty Y] :
    letI := Manifold.metrizableSpace 𝓘(ℝ,V) Y
    letI := TopologicalSpace.metrizableSpaceMetric Y
    letI := borel Y
    (∃ C : Connection V Y, IsLevi C) ∧
    ∃ (μ : Measure Y) (K : ℝ → Y → Y → ℝ), HeatKernel V μ K ∧
      (∀ C : Connection V Y, IsLevi C → ∀ o, PointHeat C μ o (fun t => K t o)) ∧
      (∀ (C : Connection V Y) (ν : Measure Y) (o : Y) (u : ℝ → Y → ℝ),
        IsLevi C → ProbabilityVolume V ν → PointHeat C ν o u →
          ν = μ ∧ ∀ t, 0 < t → u t = K t o) ∧
      (∀ t, 0 < t → ∀ x y, (y ∈ connectedComponent x → 0 < K t x y) ∧
        (y ∉ connectedComponent x → K t x y = 0)) :=
  Components.kernel

/-- Sections 2 and 9 with arbitrary components. The distance is the Riemannian
path infimum. Paths are counted on the closed interval and finite combinations
of jets may involve points of several components. -/
theorem component_tests :
    letI := Manifold.metrizableSpace 𝓘(ℝ,V) Y
    letI := TopologicalSpace.metrizableSpaceMetric Y
    letI := borel Y
    ∀ {C : Connection V Y} {μ : Measure Y} {K : ℝ → Y → Y → ℝ},
    IsLevi C → ProbabilityVolume V μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    (∀ {J : Type} [Fintype J] (c : J → ℝ) (p q : J → TestJet V Y),
      let f := fun t => ∑ i, c i * (p i).mixed (q i) (K t)
      AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
      (((∃ᶠ t in atTop, f t = 0) ∨ ∃ b : ℝ, 0 < b ∧ ∃ᶠ t in 𝓝[≠] b, f t = 0) →
        ∀ t, 0 < t → f t = 0) ∧
      ((¬ ∀ t, 0 < t → f t = 0) → (∀ᶠ t in atTop, f t < 0) ∨ ∀ᶠ t in atTop, 0 < f t)) ∧
    (∀ (a : Y) (c : ℝ → Y) (B : ℝ),
      MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) c 0 →
      riemannianEDist 𝓘(ℝ,V) a (c 0) < ⊤ →
      HasDerivAt (fun u => (riemannianEDist 𝓘(ℝ,V) a (c u)).toReal^2/2) B 0 →
      Tendsto (fun t : ℝ => 2*t*deriv (fun u => Real.log (K t a (c u))) 0)
        (𝓝[>] 0) (𝓝 (-B))) ∧
    (∀ a b : Y, (Part.paths V a b).Infinite →
      Tendsto (fun t : ℝ => t^((Module.finrank ℝ V:ℝ)/2) *
        Real.exp ((riemannianEDist 𝓘(ℝ,V) a b).toReal^2/(4*t)) * K t a b)
        (𝓝[>] 0) atTop) :=
  Components.tests

/-- Agreement of the ordinary volume and probability volume conventions for
the point-source kernel, with uniqueness and support on each component. -/
theorem ordinary_kernel [Nonempty Y] :
    letI := Manifold.metrizableSpace 𝓘(ℝ,V) Y
    letI := TopologicalSpace.metrizableSpaceMetric Y
    letI := borel Y
    (∃ C : Connection V Y, IsLevi C) ∧
    ∃ (α μ : Measure Y) (H K : ℝ → Y → Y → ℝ),
      Volume.Raw V α ∧ 0 < α.real Set.univ ∧ ProbabilityVolume V μ ∧
      μ = (α Set.univ)⁻¹ • α ∧
      (∀ C : Connection V Y, IsLevi C → ∀ o,
        PointHeat C α o (fun t => H t o) ∧ PointHeat C μ o (fun t => K t o)) ∧
      (∀ t, 0 < t → ∀ x y, K t x y = α.real Set.univ * H t x y) ∧
      (∀ (C : Connection V Y) (β : Measure Y) (o : Y) (u : ℝ → Y → ℝ),
        IsLevi C → Volume.Raw V β → PointHeat C β o u →
          β = α ∧ ∀ t, 0 < t → u t = H t o) ∧
      (∀ t, 0 < t → ∀ x y, (y ∈ connectedComponent x → 0 < H t x y) ∧
        (y ∉ connectedComponent x → H t x y = 0)) :=
  Components.ordinary

/-- Section 1. A bad positive time is detected by an open interval of strictly
positive derivative in the interior of one nonconstant minimizing segment. -/
theorem bad_time [ConnectedSpace Y] (o : Y) :
    letI := TensorIsometry.intrinsic V Y
    letI := borel Y
    ∀ {C : Connection V Y} {μ : Measure Y} {u : ℝ → Y → ℝ},
    PointHeat C μ o u → ∀ {t : ℝ}, 0 < t →
    (¬ Affine.Good V o u t ↔
      ∃ γ : ℝ → Y, γ 0 = o ∧ Affine.Minimizing V γ ∧ γ 1 ≠ o ∧
        ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
          ∀ v ∈ Set.Ioo a b, ∃ d, 0 < d ∧ HasDerivAt (u t ∘ γ) d v) :=
  TensorIsometry.bad_time o

/-- Uniform logarithmic estimate over all finite-distance pairs. -/
theorem component_log (δ : ℝ) (hδ : 0 < δ) :
    letI := Manifold.metrizableSpace 𝓘(ℝ,V) Y
    letI := TopologicalSpace.metrizableSpaceMetric Y
    letI := borel Y
    ∀ {C : Connection V Y} {μ : Measure Y} {K : ℝ → Y → Y → ℝ},
    IsLevi C → ProbabilityVolume V μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y : Y, riemannianEDist 𝓘(ℝ,V) x y < ⊤ →
      |4*t * Real.log (K t x y) + (riemannianEDist 𝓘(ℝ,V) x y).toReal^2| < δ :=
  Components.uniform_log δ hδ

/-- Section 8. Polynomial growth, with no restriction on the evaluation frame. -/
theorem component_growth (n : ℕ) :
    letI := Manifold.metrizableSpace 𝓘(ℝ,V) Y
    letI := TopologicalSpace.metrizableSpaceMetric Y
    letI := borel Y
    ∀ {C : Connection V Y} {μ : Measure Y} {K : ℝ → Y → Y → ℝ},
    IsLevi C → ProbabilityVolume V μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    ∃ m : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ y x : Y, ∀ {ι : Type} [Fintype ι]
      (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,V) y)),
      Real.sqrt (∑ v : Fin n → ι, Levi.tensor (K t x) y (a ∘ v)^2) ≤ B / t^m :=
  Components.polynomial n

/-- Section 8. One time threshold for every pair of points and every orthonormal
frame. The right hand side vanishes between different connected components. -/
theorem component_distant (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    letI := Manifold.metrizableSpace 𝓘(ℝ,V) Y
    letI := TopologicalSpace.metrizableSpaceMetric Y
    letI := borel Y
    ∀ {C : Connection V Y} {μ : Measure Y} {K : ℝ → Y → Y → ℝ},
    IsLevi C → ProbabilityVolume V μ →
    (∀ o, PointHeat C μ o (fun t => K t o)) →
    ∃ T : ℝ, 0 < T ∧ ∀ t, 0 < t → t < T → ∀ x y : Y, ∀ {ι : Type} [Fintype ι]
      (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,V) y)),
      Real.sqrt (∑ v : Fin n → ι, Levi.tensor (K t x) y (a ∘ v)^2) ≤
        if riemannianEDist 𝓘(ℝ,V) x y = ⊤ then 0
        else Real.exp ((δ - (riemannianEDist 𝓘(ℝ,V) x y).toReal^2)/(4*t)) :=
  Components.all_frames n δ hδ

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    [ChartedSpace W Z]
    [RiemannianBundle (fun x : Z => TangentSpace 𝓘(ℝ,W) x)]
    [IsManifold 𝓘(ℝ,W) ∞ Z]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,W) ∞ W (fun x : Z => TangentSpace 𝓘(ℝ,W) x)]

/-- Section 8. Lift a probability-normalized heat kernel through a Riemannian
cover. The volume ratio reduces to the arithmetic mean exactly for constant degree. -/
theorem component_cover :
    letI := Manifold.metrizableSpace 𝓘(ℝ,W) Z
    letI := TopologicalSpace.metrizableSpaceMetric Z
    letI := borel Z
    letI := Manifold.metrizableSpace 𝓘(ℝ,V) Y
    letI := TopologicalSpace.metrizableSpaceMetric Y
    letI := borel Y
    (∃ α : Measure Z, Volume.Raw W α) ∧ (∃ β : Measure Y, Volume.Raw V β) ∧
    ∀ {C : Connection W Z} {D : Connection V Y} {μ : Measure Z} {ν : Measure Y}
      {K : ℝ → Z → Z → ℝ} {L : ℝ → Y → Y → ℝ},
    IsLevi C → IsLevi D → ProbabilityVolume W μ → ProbabilityVolume V ν →
    (∀ o, PointHeat C μ o (fun t => K t o)) → (∀ o, PointHeat D ν o (fun t => L t o)) →
    ∀ {p : Z → Y} (c : RiemannianCover V W p) {t : ℝ}, 0 < t →
    (∀ (α : Measure Z) (β : Measure Y), Volume.Raw W α → Volume.Raw V β →
      ∀ (y : Y) (x : Z), letI := Sheets.count c.2.1 y
        L t y (p x) = (β.real Set.univ / α.real Set.univ) * ∑ i : p ⁻¹' {y}, K t i.val x) ∧
    ((∀ (y : Y) (x : Z), letI := Sheets.count c.2.1 y
        L t y (p x) = (Nat.card (p ⁻¹' {y}) : ℝ)⁻¹ * ∑ i : p ⁻¹' {y}, K t i.val x) ↔
      ∀ y z : Y, Nat.card (p ⁻¹' {y}) = Nat.card (p ⁻¹' {z})) ∧
    (PreconnectedSpace Y → ∀ (y : Y) (x : Z), letI := Sheets.count c.2.1 y
      L t y (p x) = (Nat.card (p ⁻¹' {y}) : ℝ)⁻¹ * ∑ i : p ⁻¹' {y}, K t i.val x) :=
  Components.covering

end CompactWithComponents

section Periods
open Bundle Manifold Riemann
open scoped Manifold

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type} [Fintype ι] {Q : ι → PDE.Factor F} {L : Submodule ℤ F}
    {x : X} {A : F →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) x}

/-- §2. Period geodesics identify the fundamental group, including coupled
quotients. The index counts the actual sheets over every point, for any
simply connected covering. -/
theorem period_sheets (s : Symmetric V X) (q : CurvatureData V x A Q L) :
    (∃ e : (L ⧸ (corootSpan Q).comap L.subtype) ≃+ Additive (FundamentalGroup X x),
      ∀ v : L, ∃ γ : Path x x,
        (∀ t : unitInterval, Endpoint V x ((t : ℝ) • A ↑v) (γ t)) ∧
        (e (((corootSpan Q).comap L.subtype).mkQ v)).toMul =
          FundamentalGroup.fromPath (.mk γ)) ∧
    ∀ {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] {p : Y → X},
      Function.Surjective p → IsCoveringMap p → ∀ z : X,
      Nonempty ((L ⧸ (corootSpan Q).comap L.subtype) ≃ {y // p y = z}) ∧
      (Finite {y // p y = z} ↔ Deck.curved Q = ⊤) ∧
      (CoverCriterion.CompactIrreducible V X →
        Finite {y // p y = z} ∧ Nat.card {y // p y = z} =
          Nat.card (L ⧸ (corootSpan Q).comap L.subtype)) :=
  ⟨s.period_classes q,fun hp c z => s.degree_on_axes q hp c z⟩

end Periods

section LeviCivita
open Bundle Manifold Riemann Riemann.Levi MeasureTheory
open scoped Manifold ContDiff

variable [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ,V) x)]

/-- Existence of a metric-compatible, torsion-free covariant derivative, and
the trace formula in every orthonormal basis for any such connection. -/
theorem levi_civita :
    (∃ C : Connection V X, IsLevi C) ∧
    ∀ C : Connection V X, IsLevi C → ∀ (f : X → ℝ), ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) 2 f →
      ∀ (x : X) {ι : Type} [Fintype ι] (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,V) x)),
        laplacian V f x = ∑ i, hessian C f x (a i) (a i) :=
  ⟨⟨Levi.cov V X,exists_levi⟩,fun _ h _ hf x _ _ a => h.trace_eq (twice_of_smooth hf) x a⟩

/-- This applies to every occurrence of ForSource above. -/
theorem heat_equation (o : X) (P : (ℝ → X → ℝ) → Prop) :
    ForSource V o P ↔
    letI : MeasurableSpace X := borel X
    (∃ (C : Connection V X) (μ : Measure X) (u : ℝ → X → ℝ),
      IsLevi C ∧ ProbabilityVolume V μ ∧ PointHeat C μ o u) ∧
    (∀ (C : Connection V X) (μ : Measure X) (u : ℝ → X → ℝ),
      IsLevi C → ProbabilityVolume V μ → PointHeat C μ o u → P u) :=
  Levi.sources o P

variable [IsRiemannianManifold 𝓘(ℝ,V) X]

/-- Smoothness as a Mathlib connection. The curvature operator in the
classification is its curvature on arbitrary vector fields. -/
theorem curvature_operator (C : Connection V X) (hc : IsLevi C) :
    CovariantDerivative.ContMDiffCovariantDerivative C ∞ ∧
    fieldCurvature C = curvatureAt V (X:=X) ∧
    ∀ (p : X) (U Y Z : (x : X) → TangentSpace 𝓘(ℝ,V) x),
      FieldAt U p → FieldAt Y p → TwiceAt Z p →
        C (fun t => C Z t (Y t)) p (U p) - C (fun t => C Z t (U t)) p (Y p) -
          C Z p (VectorField.mlieBracket 𝓘(ℝ,V) U Y p) =
          curvatureAt V p (U p) (Y p) (Z p) :=
  ⟨hc.smooth le_rfl,by funext p u v w; exact hc.evaluation u v w,
    fun _ _ _ _ hu hy hz => hc.curvature hu hy hz⟩

/-- The higher derivatives in the distant heat estimate are full multilinear
tensors. Covariant differentiation subtracts one term for each argument. -/
theorem higher_derivatives (C : Connection V X) (hc : IsLevi C) {f : X → ℝ}
    (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ f) (p : X) (n : ℕ) :
    (∀ v : Fin 0 → TangentSpace 𝓘(ℝ,V) p, Levi.tensor f p v = f p) ∧
    (∃ T : MultilinearMap ℝ (fun _ : Fin n => TangentSpace 𝓘(ℝ,V) p) ℝ,
      ∀ v, T v = Levi.tensor f p v) ∧
    (∀ a b : TangentSpace 𝓘(ℝ,V) p,
      Levi.tensor f p (Fin.cons a (fun _ : Fin 1 => b)) = hessian C f p a b) ∧
    ∀ (W : Fin n → (x : X) → TangentSpace 𝓘(ℝ,V) x), (∀ i, FieldAt (W i) p) →
      ∀ a : TangentSpace 𝓘(ℝ,V) p, Levi.tensor f p (Fin.cons a (fun i => W i p)) =
        mvfderiv 𝓘(ℝ,V) (fun y => Levi.tensor f y (fun i => W i y)) p a -
          ∑ i, Levi.tensor f p (Function.update (fun j => W j p) i (C (W i) p a)) :=
  ⟨tensor_zero f p,tensor_linear hf p n,hc.tensor_two hf,fun _ h => hc.tensor_rule hf h⟩

end LeviCivita

section PointMass
open Bundle Manifold Riemann MeasureTheory
open Riemann.IsolatedSymmetry Riemann.ProductMetric
open scoped Manifold ContDiff

variable [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [IsRiemannianManifold 𝓘(ℝ,V) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ,V) x)]

/-- Theorem 1.3. The solution from one point alone suffices. -/
theorem point_torus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {L : Submodule ℤ F} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : X ≃ᵢ Flat L) (o : X) :
    ForSource V o (fun u => alternative o u (FlatBlocks.StandardSum L) ∧
      (¬FlatBlocks.StandardSum L → eventualRise o u)) :=
  source_torus e o

variable [CompactSpace X] [ConnectedSpace X]
variable (r : ∀ x : X, ∃ f : X ≃ᵢ X, f x = x ∧ Function.Involutive f ∧
    ∀ᶠ y in 𝓝 x, f y = y → y = x)

include r

theorem point_equivalence [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (K : ℝ → X → X → ℝ) :
    FundamentalSolution V μ K ↔ HeatKernel V μ K :=
  ((IsolatedSymmetry.criterion (E:=V)).mpr r).delta_iff

/-- At one pole existence and uniqueness hold for a solution with delta initial data
tested against smooth functions. Only its positive-time values are determined. -/
theorem point_uniqueness [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    (v : ProbabilityVolume V μ) (o : X) :
    (∃ f, DeltaSolution V μ o f) ∧
      ∀ f g, DeltaSolution V μ o f → DeltaSolution V μ o g →
        ∀ t, 0 < t → f t = g t :=
  ((IsolatedSymmetry.criterion (E:=V)).mpr r).source_at o v

/-- Theorems 1.1 and 12.1. ForSource requires existence and tests every solution of
the heat equation with a unit mass at o. ProductList permits arbitrary smooth factors. -/
theorem point_classification (o : X) :
    ForSource V o (fun u =>
      (List.TFAE [∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, snapshot o u (t n),
        ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, γ 0 = o → Segment γ → 0 < dist o (γ 1) →
          StrictAntiOn (u t ∘ γ) (Set.Icc (0:ℝ) 1),
        ProductList V X, ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, snapshot o u (t n)] ∧
        (¬ProductList V X → {t | snapshot o u t}.Finite)) ∧
      (CoverCriterion.CompactIrreducible V X → ¬ProductList V X → eventualRise o u) ∧
      (∀ t, 0 < t → ¬snapshot o u t →
        ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
          ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ ∀ v ∈ Set.Ioo a b, ∃ d : ℝ, 0 < d ∧
            HasDerivAt (u t ∘ γ) d v)) :=
  source_product r o

/-- Theorem 1.2 for every admissible root system and period lattice. -/
theorem point_irreducible (i : CoverCriterion.CompactIrreducible V X) (o : X) :
    HasCoordinates V X ∧
    ForSource V o (fun u =>
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        {ι : Type} [Fintype ι] {Q : ι → Factor F} {L : Submodule ℤ F},
        Restricted V X Q L → ∀ c : Cartan Q, alternative o u (c.Listed L) ∧
          (¬c.Listed L → eventualRise o u)) :=
  source_table r i o

end PointMass

section StandardManifold
open Bundle Manifold Riemann
open scoped Manifold ContDiff

variable [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [IsRiemannianManifold 𝓘(ℝ,V) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ,V) x)]

/-- Theorem 1.3 on any Riemannian realization of any lattice quotient. -/
theorem standard_torus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {L : Submodule ℤ F} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : X ≃ᵢ Flat L) :
    ForHeat V X (fun K => Equivalent K (FlatBlocks.StandardSum L) ∧
      (¬FlatBlocks.StandardSum L → {t | Good K t}.Finite ∧ FixedRise K) ∧
      ∀ o : X, PoleClaim K o (FlatBlocks.StandardSum L) ∧
        (¬FlatBlocks.StandardSum L → LateRiseAt K o)) :=
  IsolatedSymmetry.torus e

variable [CompactSpace X] [ConnectedSpace X]

theorem symmetry_test : Riemann.Symmetric V X ↔
    ∀ x : X, ∃ f : X ≃ᵢ X, f x = x ∧ Function.Involutive f ∧
      ∀ᶠ y in 𝓝 x, f y = y → y = x :=
  IsolatedSymmetry.criterion

variable (r : ∀ x : X, ∃ f : X ≃ᵢ X, f x = x ∧ Function.Involutive f ∧
    ∀ᶠ y in 𝓝 x, f y = y → y = x)

include r

theorem tensor_splitting : Riemann.Splits X ↔ ProductMetric.SmoothSplit V X :=
  ProductMetric.split_iff ((symmetry_test (V:=V)).mpr r)

theorem smooth_irreducible : Irreducible X ↔ CoverCriterion.CompactIrreducible V X :=
  CoverCriterion.irreducible ((symmetry_test (V:=V)).mpr r)

/-- Theorems 1.1 and 12.1. ForHeat supplies existence and quantifies over every
classical solution kernel. The equivalence also holds from any fixed point o. -/
theorem standard_classification :
    ForHeat V X (fun K =>
      List.TFAE [∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, Good K (t n),
        Strict K, SmoothListed V X,
        ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, Good K (t n)] ∧
      (¬SmoothListed V X → {t | Good K t}.Finite) ∧
      ∀ o : X, PoleClaim K o (SmoothListed V X) ∧
        (CoverCriterion.CompactIrreducible V X → ¬SmoothListed V X → LateRiseAt K o)) :=
  IsolatedSymmetry.classification r

/-- Theorem 1.2. Irreducibility uses a simply connected Riemannian cover
and excludes diffeomorphisms carrying the tensor to a nontrivial product. -/
theorem standard_irreducible (i : CoverCriterion.CompactIrreducible V X) :
    HasCoordinates V X ∧
    ForHeat V X (fun K =>
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        {ι : Type} [Fintype ι] {Q : ι → Factor F} {L : Submodule ℤ F},
        Restricted V X Q L → ∀ c : Cartan Q, Equivalent K (c.Listed L) ∧
          (¬c.Listed L → {t | Good K t}.Finite ∧ FixedRise K) ∧
          ∀ o : X, PoleClaim K o (c.Listed L) ∧ (¬c.Listed L → LateRiseAt K o)) :=
  IsolatedSymmetry.irreducible r i

end StandardManifold

section ManifoldDomain
open Bundle Manifold MeasureTheory
open scoped Manifold

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]

/-- Theorems 1.1, 1.2, 12.1. Existence and universal quantification over
classical kernels on the Borel space are part of these claims. -/
theorem manifold :
    Riemann.GlobalClaim V X ∧ Riemann.IrreducibleClaim V X ∧ Riemann.FiniteClaim V X :=
  Riemann.manifold_classification

/-- Theorem 1.1 with both time quantifiers written out, and Theorem 12.1. -/
theorem classical [MeasurableSpace X] [BorelSpace X] (s : Riemann.Symmetric V X)
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : Riemann.HeatKernel V μ K) :
    List.TFAE [∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, t n ∈ goodTimes K,
      strict K, Riemann.Listed X,
      ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, t n ∈ goodTimes K] ∧
    (¬Riemann.Listed X → (goodTimes K).Finite) :=
  ⟨s.classification k,(s.classification k).finite⟩

/-- The classification for the canonical metric kernel, including existence. -/
theorem general (s : Riemann.Symmetric V X) :
    (∃ K, Canonical (X := X) K) ∧ ∀ K, Canonical (X := X) K →
      List.TFAE [¬BddAbove (goodTimes K), (goodTimes K).Infinite, Riemann.Listed X, strict K] := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,K,k⟩ := s.kernel.1
  refine ⟨⟨K,s.canonical k⟩,?_⟩
  intro L h
  obtain ⟨ν,l⟩ := (s.canonical_iff L).mp h
  have a := s.classification l
  tfae_have 1 ↔ 2 := Riemann.late_iff.symm.trans ((List.TFAE.out a 0 3).trans Riemann.infinitely_iff)
  tfae_have 2 ↔ 3 := Riemann.infinitely_iff.symm.trans (List.TFAE.out a 3 2)
  tfae_have 3 ↔ 4 := List.TFAE.out a 2 1
  tfae_finish

/-- Theorem 1.2 in the given geometry. The same complete geodesic works
at every time past a single threshold. No choice of root coordinates is needed. -/
theorem excluded (s : Riemann.Symmetric V X) (i : Riemann.Irreducible X)
    (K : ℝ → X → X → ℝ) (k : Canonical K) (hn : ¬Riemann.Listed X) :
    (goodTimes K).Finite ∧ ∃ γ : ℝ → X, Riemann.Geodesic (dist (γ 0) (γ 1)) γ ∧
      Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
      ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, T ≤ t → ∃ d : ℝ, 0 < d ∧
        HasDerivAt (fun u => K t (γ 0) (γ u)) d 1 := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,h⟩ := (s.canonical_iff K).mp k
  exact s.excluded h i hn

/-- Intrinsic order on every maximal flat. Existence is included. -/
theorem maximal_flats [MeasurableSpace X] [BorelSpace X] (s : Riemann.Symmetric V X)
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : Riemann.HeatKernel V μ K)
    (h : ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, t n ∈ goodTimes K) :
    (∃ S : Set X, Riemann.MaximalFlat S) ∧
      ∀ S : Set X, Riemann.MaximalFlat S → Riemann.IntrinsicFlatOrder S :=
  s.flat_corollary k h

section FlatImages
open Riemann Set
open scoped ContDiff RealInnerProductSpace
attribute [local instance] tangentFinite

variable (s : Symmetric V X)
include s

/-- All flat maps, with no injectivity or compactness assumption on their images. -/
theorem flat_immersion {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (f : W → X) : FlatMap f ↔
    ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ f ∧
    (∀ a v w : W, ⟪mfderiv 𝓘(ℝ,W) 𝓘(ℝ,V) f a v,mfderiv 𝓘(ℝ,W) 𝓘(ℝ,V) f a w⟫ = ⟪v,w⟫) ∧
    ∀ a v : W, Affine.GeodesicEquation V (fun t : ℝ => f (t • v + a)) :=
  s.immersion

theorem maximal_images (x : X) (S : Set X) :
    (MaximalFlat S ↔ ImmersedFlat V S ∧ ∀ U, ImmersedFlat V U → S ⊆ U → U ⊆ S) ∧
    (MaximalFlat S ∧ x ∈ S ↔
      ∃! F : Submodule ℝ (TangentSpace 𝓘(ℝ,V) x), FlatAxes V x F.subtypeₗᵢ ∧
        S = axisImage V x F) :=
  ⟨s.max_immersed,s.flat_at x S⟩

/-- Every maximal tangent flat exponentiates to a smooth torus with induced
metric. Its intrinsic classical heat kernel strictly decreases. -/
theorem embedded_order [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : HeatKernel V μ K) (hi : ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, t n ∈ goodTimes K)
    (x : X)
    (F : Submodule ℝ (TangentSpace 𝓘(ℝ,V) x)) (hf : FlatAxes V x F.subtypeₗᵢ) :
    ∃ (L : Submodule ℤ F) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (_ : ChartedSpace F (Flat L))
      (_ : RiemannianBundle (fun z : Flat L => TangentSpace 𝓘(ℝ,F) z))
      (g : Flat L → X), Symmetric F (Flat L) ∧ FlatBlocks.StandardSum L ∧ ForHeat F (Flat L) Strict ∧
      (∀ v : F, v ∈ L ↔ Endpoint V x v x) ∧
      (∀ v : F, Endpoint V x v (g (proj L v))) ∧ range g = axisImage V x F ∧
      Isometry g ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,V) ∞ g ∧
      ∀ z, ∀ u v : TangentSpace 𝓘(ℝ,F) z,
        ⟪mfderiv 𝓘(ℝ,F) 𝓘(ℝ,V) g z u,mfderiv 𝓘(ℝ,F) 𝓘(ℝ,V) g z v⟫ = ⟪u,v⟫ :=
  s.embedded_order k hi x F hf

end FlatImages

/-- The converse fails on a four-dimensional compact symmetric space. -/
theorem flat_converse :
    ∃ (Y : Type) (_ : MetricSpace Y)
      (p : Round.Pair (EuclideanSpace ℝ (Fin 3)) → Y),
      Round.Projection 1 (Real.sqrt 3) p ∧
      ∃ (B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℝ B)
        (_ : FiniteDimensional ℝ B) (_ : ChartedSpace B Y)
        (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,B) y)),
          Riemann.Symmetric B Y ∧ Riemann.AllFlats Y ∧
          Riemann.ForHeat B Y (fun K => (goodTimes K).Finite) ∧
          (∃ K, Canonical (X := Y) K) ∧ ∀ K, Canonical (X := Y) K → (goodTimes K).Finite :=
  Round.counterexample

end ManifoldDomain

open Bundle Manifold in
open scoped Manifold in
/-- Construction of the geometric and analytic polar data from the intrinsic manifold hypotheses. -/
theorem polar [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X) (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (Q : J → Factor W) (Λ : Submodule ℤ W) (g : MetricRoots X Q Λ),
      g.T.pole = x ∧ Riemann.Coordinates V g ∧ PolarAnalysis g ∧
      ∀ [MeasurableSpace X] [BorelSpace X] {μ : MeasureTheory.Measure X}
        {K : ℝ → X → X → ℝ}, Riemann.HeatKernel V μ K → Riemann.SheetAnalysis g μ K :=
  s.sheets x

open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- Classical heat on the full manifold domain, relative to probability volume. -/
theorem heat [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [MeasurableSpace X] [BorelSpace X] (s : Riemann.Symmetric V X) :
    (∃ (ν : Measure X) (K : ℝ → X → X → ℝ), Riemann.HeatKernel V ν K) ∧
    (∀ (ν η : Measure X) (K L : ℝ → X → X → ℝ), Riemann.HeatKernel V ν K → Riemann.HeatKernel V η L →
      ν = η ∧ ∀ t, 0 < t → K t = L t) ∧
    ∀ (ν : Measure X) (K : ℝ → X → X → ℝ), Riemann.HeatKernel V ν K →
      Walk.Kernel ν K ∧ (∀ t, 0 < t → ∀ x y, K t x y = K t y x) ∧
      ∀ x y, AnalyticOnNhd ℝ (fun t => K t x y) (Set.Ioi (0:ℝ)) :=
  ⟨s.kernel.1,s.kernel.2,fun _ _ k => s.fundamental k⟩

open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- The metric walk and the classical heat kernel have exactly the same
positive-time values on the entire symmetric manifold domain. -/
theorem walk [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [MeasurableSpace X] [BorelSpace X] (s : Riemann.Symmetric V X) (K : ℝ → X → X → ℝ) :
    Canonical K ↔ ∃ ν : Measure X, Riemann.HeatKernel V ν K :=
  s.canonical_iff K

open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- The positive implication holds on every listed presentation. At the coroot
lattice the late-time converse and the fixed-geodesic assertion are proved too. -/
theorem restricted [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) (c : Cartan Q) :
    Riemann.ForHeat V X (fun K =>
      (PositiveForm Q Λ → Riemann.Strict K) ∧ (c.Listed Λ → Riemann.Strict K) ∧
      (Λ = corootSpan Q → (Riemann.ArbitrarilyLate K ↔ c.Listed Λ) ∧
        (¬c.Listed Λ → Riemann.FixedRise K))) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨s.kernel.1,fun _ _ k => q.order s k c⟩

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite in
open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- The ordinary off-cut input to Sections 11 and 12, with the first
coefficient recovered from the intrinsic heat kernel. -/
theorem interior [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W}
    (q : Riemann.Restricted V X Q (corootSpan Q)) :
    Riemann.ForHeat V X (fun K =>
      let G := fun t z => K t (q.expo 0) (q.expo (q.J.axis z))
      (∀ x, ClassicalType.Star Q x → Nonempty (Riemann.InteriorAt Q x G)) ∧
      ClassicalType.TransportInput Q (Riemann.correction Q G) ∧
      ClassicalType.InteriorCorrection Q G) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  refine ⟨s.kernel.1,fun _ _ k => ?_⟩
  have a := q.star_flow s k rfl
  exact ⟨a.interior,a.transport,a.interior_correction⟩

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite in
open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- Lemma 11.1, including the C¹ remainder and the formula for b'(0). -/
theorem stratum [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W}
    (q : Riemann.Restricted V X Q (corootSpan Q)) :
    Riemann.ForHeat V X (fun K =>
      let G := fun t z => K t (q.expo 0) (q.expo (q.J.axis z))
      ∀ a d, Stratum.Line Q a d → Stratum.Formula Q G a d) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨s.kernel.1,fun _ _ k => q.stratum s k rfl⟩

open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- All time quantifiers for a Cartan presentation at coroot periods.
The presentation is a geometric hypothesis, with no analytic inputs. -/
theorem coroot [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W}
    (q : Riemann.Restricted V X Q (corootSpan Q)) (c : Cartan Q) :
    Riemann.ForHeat V X (fun K =>
      Riemann.Equivalent K (c.Listed (corootSpan Q)) ∧
        (¬c.Listed (corootSpan Q) → {t | Riemann.Good K t}.Finite ∧ Riemann.FixedRise K)) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨s.kernel.1,fun _ _ k => q.coroot s k c rfl⟩

open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- Theorem 1.1, sufficiency of the full product list. -/
theorem positive [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X) :
    Riemann.ForHeat V X (fun K => Riemann.Listed X →
      Riemann.Strict K ∧ Riemann.ArbitrarilyLate K ∧ Riemann.InfinitelyOften K) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨s.kernel.1,fun _ _ k => s.sufficient k⟩

open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- The mixed-period obstruction for an arbitrary compact symmetric manifold.
Infinitely many distinct good times force the period decomposition at every pole. -/
theorem separation [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X) (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (Q : J → Factor W) (Λ : Submodule ℤ W) (g : MetricRoots X Q Λ),
      g.T.pole = x ∧ Riemann.Coordinates V g ∧
        Riemann.ForHeat V X (fun K => Riemann.InfinitelyOften K → Deck.Decomposition Q Λ) := by
  obtain ⟨W,_,_,_,J,_,Q,Λ,g,hx,hc⟩ := s.metric_roots x
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨W,inferInstance,inferInstance,inferInstance,J,inferInstance,Q,Λ,g,hx,hc,
    s.kernel.1,fun _ _ k => hc.restricted.sectors s k⟩

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- The metric product and the induced symmetric geometry of every factor.
The same coordinates work simultaneously for all classical kernels. -/
theorem product [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X) (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (Q : J → Factor W) (Λ : Submodule ℤ W) (q : Riemann.Restricted V X Q Λ),
      q.expo 0 = x ∧ Riemann.ForHeat V X (fun K =>
        Riemann.InfinitelyOften K → q.Decomposes) := by
  obtain ⟨W,_,_,_,J,_,Q,Λ,q,hx,h⟩ := s.factors_at x
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨W,inferInstance,inferInstance,inferInstance,J,inferInstance,Q,Λ,q,hx,
    s.kernel.1,fun _ _ k hi => h (q.sectors s k hi)⟩

open Bundle Manifold in
open scoped Manifold in
/-- Full span suffices for a compact simply connected cover at coroot periods. -/
theorem universal [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) (hc : Deck.curved Q = ⊤) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace V Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,V) y)) (p : Y → X),
      Riemann.Symmetric V Y ∧ Riemann.SmoothCover V p ∧ SimplyConnectedSpace Y ∧
      Nonempty (Riemann.Restricted V Y Q (corootSpan Q)) := q.universal s hc

open Bundle Manifold in
open scoped Manifold in
/-- Conditional manifold reduction. The premise concerns geometry alone. -/
theorem blocks [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (h : ∀ {Y : Type} [MetricSpace Y] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [FiniteDimensional ℝ W] {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W},
      Riemann.Realizes Y Q Λ → Deck.RootConnected Q → Riemann.Irreducible Y ∧ Nonempty (Cartan Q)) :
    Riemann.GlobalClaim V X ∧ Riemann.FiniteClaim V X :=
  ⟨Riemann.global_of_blocks h,(Riemann.global_of_blocks h).finite⟩

open Bundle Manifold in
open scoped Manifold in
/-- Intrinsic irreducibility is exactly the nonempty spanning connected root condition. -/
theorem irreducible [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) :
    Riemann.Irreducible X ↔ Deck.RootConnected Q := q.irreducible_iff s

open Bundle Manifold in
open scoped Manifold in
/-- Joint reduction to existence of the coordinate families. -/
theorem reduction [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (h : ∀ {Y : Type} [MetricSpace Y] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      [FiniteDimensional ℝ W] {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W},
      Riemann.Realizes Y Q Λ → Deck.RootConnected Q → Nonempty (Cartan Q)) :
    Riemann.GlobalClaim V X ∧ Riemann.IrreducibleClaim V X ∧ Riemann.FiniteClaim V X :=
  Riemann.CartanProblem.claims h

open Bundle Manifold MeasureTheory in
open scoped Manifold in
/-- The time and fixed-geodesic claims for every Cartan presentation,
with arbitrary periods. This assertion takes the presentation as input. -/
theorem cartan [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) (c : Cartan Q) :
    Riemann.ForHeat V X (fun K =>
      Riemann.Equivalent K (c.Listed Λ) ∧
        (¬c.Listed Λ → {t | Riemann.Good K t}.Finite ∧ Riemann.FixedRise K)) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨s.kernel.1,fun _ _ k => q.cartan s k c⟩

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite in
open Bundle Manifold MeasureTheory in
/-- Section 2. The closed invariant radial operator, dominant weights and heat expansion.
The pole is arbitrary. Both the flat presentation and the heat kernel exist. -/
theorem spectrum [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X) (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (Q : J → Factor W) (Λ : Submodule ℤ W) (q : Riemann.Restricted V X Q Λ),
      q.expo 0 = x ∧ Riemann.ForHeat V X (fun K =>
        Harmonic.InvariantSpectrum Q Λ (fun t z => K t x (q.expo (q.J.axis z)))) :=
  s.spectrum_at x

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite in
open Bundle Manifold MeasureTheory in
/-- The same conclusions for every prescribed restricted presentation and all periods. -/
theorem spectral_formula [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) :
    Riemann.ForHeat V X (fun K =>
      Harmonic.InvariantSpectrum Q Λ (fun t z => K t (q.expo 0) (q.expo (q.J.axis z)))) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  exact ⟨s.kernel.1,fun _ _ k => q.spectrum s k⟩

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite in
open Bundle Manifold in
/-- Section 2. Restriction, smooth extension, integration and the radial operator
for the connected isotropy of the group generated by pairs of point symmetries. -/
theorem restriction [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) :
    (∃ σ : X → X ≃ᵢ X, ∀ x, Riemann.AtPoint V x (σ x)) ∧
    ∀ σ : X → X ≃ᵢ X, (∀ x, Riemann.AtPoint V x (σ x)) →
      Riemann.PolarRestriction V σ (q.expo 0) Q Λ (q.expo ∘ q.J.axis) := by
  obtain ⟨R⟩ := s.reflections
  exact ⟨⟨R.s,R.point⟩,q.restriction s⟩

open Bundle Manifold in
open scoped Manifold in
/-- Closed affine chambers, minimizing segments, and the explicit central bisectors of §2. -/
theorem alcove [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) :
    Riemann.FlatChambers Q Λ (q.expo ∘ q.J.axis) ∧
    (Riemann.Irreducible X → (∃ u, Dynkin.Frame Q u) ∧
      ∀ u, ∀ f : Dynkin.Frame Q u, (∃! θ, Harmonic.Alcove.Highest Q u θ) ∧
        ∀ θ, ∀ h : Harmonic.Alcove.Highest Q u θ,
          Riemann.BisectorLaws Λ (q.expo ∘ q.J.axis) f h) :=
  ⟨q.chambers s,q.bisectors s⟩

open Bundle Manifold in
open scoped Manifold in
/-- Global forms in §2. The covering projection is part of the marking. -/
theorem quotients [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) :
    ∃ (R : Riemann.Reflections V X)
      (d : Riemann.CentralAction Q Λ (q.expo ∘ q.J.axis) R.s), q.Forms R d := by
  obtain ⟨R⟩ := s.reflections
  obtain ⟨d⟩ := q.central_action s R
  exact ⟨R,d,q.forms s R d⟩

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite in
open Bundle Manifold MeasureTheory Harmonic in
open scoped Manifold in
/-- The simultaneous weak coordinate and strict geodesic conclusions of §3. -/
theorem simplex [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric V X) (h : Riemann.HeatKernel V μ K)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) {m : ℕ} (c : Ordered.Coordinates m W)
    (hc : Ordered.Conditions c Λ (jac Q (fun i => Module.finrank ℝ (q.J.root i)))
      (fun t x => K t (q.expo 0) (q.expo (q.J.axis x)))) :
    Ordered.Nonincreasing c (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) ∧
      Riemann.Strict K :=
  q.simplex s h c hc

open Harmonic in
/-- The two separate rank-two contributions in both angular units and turns. -/
theorem mix_two {r : ℝ} {u v : V} (hf : HexFrame r u v) (hs : space ![u,v] = ⊤) :
    AngularSigns ![u,v] (hexShort (rescale r u) (rescale (3*r) v)) ∧
    AngularSigns ![u,v] (hexLong (rescale r u) (rescale (3*r) v)) :=
  ⟨(hex_signs hf hs).1.angular_signs,(hex_signs hf hs).2.angular_signs⟩

open Harmonic PDE.Four in
/-- Appendix A for each of the two rank-four lists, including the factor of four. -/
theorem mix_four {r : ℝ} {u v w z : V} (hf : Quad r u v w z)
    (hs : space (axes u v w z) = ⊤) :
    AngularSigns (axes u v w z)
      (fourShort (rescale r u) (rescale r v) (rescale r w) (rescale r z)) ∧
    AngularSigns (axes u v w z)
      (fourLong (rescale r u) (rescale r v) (rescale r w) (rescale r z)) :=
  ⟨(four_signs hf hs).1.angular_signs,(four_signs hf hs).2.angular_signs⟩

section OrbitAnalysis
open Bundle Manifold MeasureTheory Riemann
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Symmetric E X) (k : HeatKernel E μ K)
include s k
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

/-- §3. The strict diagonal peak and the entire spectral series on every complete geodesic. -/
theorem orbits {d : ℝ} {γ : ℝ → X} (hg : Geodesic d γ) {t : ℝ} (ht : 0 < t) :
    letI := s.manifold
    (∀ x y, x ≠ y → K t x y < K t x x) ∧
    ∃ F : Modes.Rate E X → ℂ → ℂ,
      (∀ i, Differentiable ℂ (F i)) ∧
      (∀ i z, ‖F i z‖ ≤ (Module.finrank ℝ (Modes.space E X i.1) : ℝ) *
        Real.exp (-i.1*t + ‖z‖ * d * Real.sqrt i.1)) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun a : Finset (Modes.Rate E X) => fun z => ∑ i ∈ a, F i z)
        (fun z => ∑' i, F i z) atTop (Metric.closedBall 0 R)) ∧
      AnalyticOnNhd ℂ (fun z => ∑' i, F i z) Set.univ ∧
      ∀ u : ℝ, HasSum (fun i => F i u) (K t (γ 0) (γ u) : ℂ) := by
  letI := s.manifold
  obtain ⟨D,_,hp,h⟩ := s.entire k
  obtain ⟨U,_,_,_,he,_,hf⟩ := h d γ hg
  obtain ⟨F,ha,_,hb,hu,hn,hr⟩ := hf t ht
  exact ⟨fun x y hxy => (hp x y hxy t ht).2,F,ha,hb,hu,hn,fun u => by rw [← he u]; exact hr u⟩

/-- §3. A symmetry of the period lattice, Weyl group and radial density need not be
given as an isometry of the manifold. -/
theorem extra {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (T : V ≃ₗᵢ[ℝ] V)
    (d : Harmonic.Extra Q Λ (fun i => Module.finrank ℝ (q.J.root i)) T) :
    ∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis (T v))) =
      K t (q.expo 0) (q.expo (q.J.axis v)) :=
  (q.extra s k T d).2.1

end OrbitAnalysis

section Cyclic
open TypeA Finset
omit [FiniteDimensional ℝ V]
variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {L : Submodule ℤ V}

/-- §4. Every degree is realized uniquely. Indices for partial sums start at zero. -/
theorem cyclic (h : TypeA.Frame r e) (lo : coroots e ≤ L) (hi : L ≤ weights e) :
    let d := TypeA.index e L
    d ∣ n ∧
    (∀ a : ℕ, a ∣ n → ∃! M : Submodule ℤ V,
      coroots e ≤ M ∧ M ≤ weights e ∧ TypeA.index e M = a) ∧
    (∀ [NeZero n] (x : V), Antitone (atIndex r e x) →
      (InCell L x ↔ atIndex r e x ⊥ - atIndex r e x ⊤ ≤ 1 ∧
        ∀ b : Fin n, 0 < b.val → n / d ∣ b.val →
          (∑ i ∈ Iio b, atIndex r e x i) ≤ (b.val:ℝ)*(n-b.val)/(2*n))) ∧
    ∀ b : Fin n → ℤ, integerOn L (∑ j, b j • TypeA.omega r e (Iio j)) ↔
      (d:ℤ) ∣ ∑ j, b j * j.val :=
  ⟨h.index_dvd lo hi,fun _ => h.realize,fun _ hx => h.sorted_cell lo hi hx,h.selection lo hi⟩

/-- §4. All minimizers, including ties, before passage to the Weyl chamber. -/
theorem cyclic_modes {ι : Type} [Fintype ι] {R : ι → Factor V}
    (h : TypeA.Weights r m e R) (lo : coroots e ≤ L) (hi : L ≤ weights e)
    (hm : 0 < m ∨ TypeA.index e L = 1) :
    let d := TypeA.index e L
    (SmallDegree n d ∧ Harmonic.Attained L R (single n r m d) ∧
      ∀ x, (integerOn L x ∧ x ≠ 0 ∧ Harmonic.energy R x = single n r m d) ↔
        Singles r e d x) ∨
    (LargeDegree n d ∧ Harmonic.Attained L R (highest n r m) ∧
      ∀ x, (integerOn L x ∧ x ≠ 0 ∧ Harmonic.energy R x = highest n r m) ↔
        TypeA.Pair r e x) := by
  rcases degree_cases h.rank (h.index_dvd lo hi) with hs|hs
  · exact .inl ⟨hs,h.low_attained lo hi hs,fun _ =>
      ⟨fun hx => (h.low lo hi hs hx.1 hx.2.1).2 hx.2.2,h.one_info lo hi hs⟩⟩
  have hp : 0 < m := hm.resolve_right (by unfold LargeDegree at hs;omega)
  exact .inr ⟨hs,h.high_attained lo hi hs hp,fun _ =>
    ⟨fun hx => (h.high lo hi hs hp hx.1 hx.2.1).2 hx.2.2,by
      rintro ⟨i,j,hne,rfl⟩;exact h.root_info hi hne⟩⟩

end Cyclic

section CyclicHeat
open Bundle Manifold MeasureTheory Riemann TypeA
open scoped ContDiff Manifold

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

/-- §4. First nonconstant heat terms up to an additive constant and a positive factor. -/
theorem cyclic_terms {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric E X) (k : HeatKernel E μ K)
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) {n : ℕ} {e : Fin n → V} {r m : ℝ}
    (h : TypeA.Family r m e Q) :
    let d := TypeA.index e Λ
    ∃ (τ : Type) (D : Spectrum V τ), Harmonic.Law Λ Q D ∧ (∀ x, D.layer 0 x = 1) ∧
      (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v) ∧
      ((SmallDegree n d ∧ TypeA.Leading D (single n r m d) (fun x => (elementary r e d x).re)) ∨
       (LargeDegree n d ∧ TypeA.Leading D (highest n r m) (fun x => ‖elementary r e 1 x‖^2))) :=
  q.cyclic s k h

theorem cyclic_flat {n : ℕ} {e : Fin n → V} {r : ℝ} (h : TypeA.Frame r e)
    [DiscreteTopology (coroots e)] {K : ℝ → Flat (coroots e) → Flat (coroots e) → ℝ}
    (k : Canonical K) :
    ∃ (τ : Type) (D : Spectrum V τ), (∀ t, 0 < t → ∀ x y,
      K t (proj (coroots e) x) (proj (coroots e) y) = D.profile t (y-x)) ∧
      TypeA.Leading D (single n r 0 1) (fun x => (elementary r e 1 x).re) :=
  h.flat_term k

end CyclicHeat

section CyclicHeat
open Bundle Manifold MeasureTheory Riemann TypeA
open scoped ContDiff Manifold

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

/-- Exact classification and explicit late tests for every central degree in type A. -/
theorem cyclic_tests {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric E X) (k : HeatKernel E μ K)
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) {n : ℕ} {e : Fin n → V} {r m : ℝ}
    (h : TypeA.Family r m e Q) :
    Riemann.Equivalent K (n = 4 ∧ TypeA.index e Λ = 2) ∧
      (¬ (n = 4 ∧ TypeA.index e Λ = 2) → {t | Riemann.Good K t}.Finite ∧ Riemann.FixedRise K) :=
  q.cyclic_classification s k h

end CyclicHeat

section Signed
open ClassicalType Harmonic.Alcove
variable {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    {n : ℕ} {f : Fin (n+1) → V} {r s l m : ℝ}

omit [FiniteDimensional ℝ V] in
/-- §5. Rank is n+1. The squared length of each coordinate vector is r. -/
theorem signed_forms (h : ClassicalType.Family r s l m f Q) (c : CentralForm Q Λ) (w : Weyl Q) :
    (corootSpan Q = base f l ∧ coweights Q = if 0 < s then cube f else half f) ∧
    (Λ = cube f ∨ l = 0 ∧ Λ = even f ∨ s = 0 ∧ Λ = half f ∨
      s = 0 ∧ l = 0 ∧ Even (n+1) ∧
      (Λ = extension f ∨ Λ = even f ⊔ Submodule.span ℤ {halfSum f - f 0}) ∧
      ∃ b : Fin (n+1) → V, ClassicalType.Family r 0 0 m b Q ∧ Λ = extension b) ∧
    ∀ x, ∃ p : Equiv.Perm (Fin (n+1)), let a := magnitude f x ∘ p
      Antitone a ∧ r*Harmonic.energy Q x =
        ∑ i, (a i ^ 2 + (((n-i.val:ℕ):ℝ)*m+s/2+l)*a i) :=
  ⟨h.lattices (Dynkin.arrangement c w),h.forms c,h.dispersion.ordered⟩

end Signed

section Signed
open ClassicalType Harmonic.Alcove
variable {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    {n : ℕ} {f : Fin (n+1) → V} {r s l m : ℝ}


variable {τ : Type} {D : Spectrum V τ}

/-- The vector, mixed-root and rank-six spin layers on their respective lattices. -/
theorem signed_terms [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (h : ClassicalType.Family r s l m f Q) (law : Harmonic.Law Λ Q D) (hn : 2 ≤ n) :
    (Λ = even f → l = 0 → vectorPrice n m s < halfPrice n m s →
      TypeA.Leading D (ClassicalType.minimum n r m s) (axesSum r f 1)) ∧
    (Λ = half f → TypeA.Leading D (mixedCost n r s l m) (mixedSum r f)) ∧
    (Λ = extension f → s = 0 → l = 0 →
      (7 ≤ n → TypeA.Leading D (mixedCost n r 0 0 m) (mixedSum r f)) ∧
      (n = 5 → TypeA.Leading D (halfCost 5 r 0 0 m) (spinSum r f))) ∧
    (Even (n+1) → ∀ x, spinSum r f x = 2^n*(spinCos r f x + spinSin r f x)) := by
  refine ⟨?_,?_,?_,spin_sum_eq⟩
  · rintro rfl rfl he
    exact h.vector_term law he
  · rintro rfl
    exact h.full_term hn law
  rintro rfl rfl rfl
  exact ⟨fun he => h.ext_term he law,by rintro rfl;exact h.six_term law⟩

theorem even_flat (c : Chart r f) (hn : 4 ≤ n) [DiscreteTopology (even f)]
    {K : ℝ → Flat (even f) → Flat (even f) → ℝ} (k : Canonical K) :
    ∃ (τ : Type) (D : Spectrum V τ), (∀ t, 0 < t → ∀ x y,
      K t (proj (even f) x) (proj (even f) y) = D.profile t (y-x)) ∧
      TypeA.Leading D (ClassicalType.minimum n r 0 0) (axesSum r f 1) := c.flat_term hn k

end Signed

section SignedGradient
open Bundle Manifold MeasureTheory Riemann ClassicalType
open scoped ContDiff Manifold

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

/-- Every positive time on the full signed lattice, at both minimizing representatives. -/
theorem signed_gradient {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric E X) (k : HeatKernel E μ K)
    {ι : Type} [Fintype ι] {Q : ι → Factor V}
    {n : ℕ} {f : Fin (n+1) → V} {r u l m : ℝ}
    (q : Restricted E X Q (half f)) (h : ClassicalType.Family r u l m f Q)
    (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    let B := fderiv ℝ (fun v => K t (q.expo 0) (q.expo (q.J.axis v))) (Full.center f)
    InCell (half f) (Full.center f) ∧ InCell (half f) (Full.center f-halfSum f) ∧
    ∃ b, Full.Gradient f B b ∧ (b ≠ 0 → B (Full.center f) * B (Full.center f-halfSum f) < 0) := by
  obtain ⟨b,hb⟩ := q.full_gradient s k h ht
  exact ⟨(Full.full_cell h.toChart hn).1,Full.other_cell h.toChart hn,b,hb,hb.opposite hn⟩

end SignedGradient

section SignedTests
open Bundle Manifold MeasureTheory Riemann ClassicalType
open scoped ContDiff Manifold

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

open ClassicalType.Band

/-- §5 classification including the independent edge and second-layer tests. -/
theorem signed_tests {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric E X) (k : HeatKernel E μ K)
    {ι : Type} [Fintype ι] {Q : ι → Factor V}
    {n : ℕ} {f : Fin (n+1) → V} {r u l m : ℝ} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (h : ClassicalType.Family r u l m f Q) :
    Riemann.Equivalent K (ClassicalType.Listed f u l Λ) ∧
      (¬ClassicalType.Listed f u l Λ → {t | Riemann.Good K t}.Finite ∧ Riemann.FixedRise K) :=
  q.signed_classification s k h

theorem signed_tie {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric E X) (k : HeatKernel E μ K)
    {ι : Type} [Fintype ι] {Q : ι → Factor V}
    {f : Fin (2+1) → V} {r u m : ℝ}
    (q : Restricted E X Q (even f)) (h : ClassicalType.Family r u 0 m f Q)
    (he : vectorPrice 2 m u = halfPrice 2 m u) :
    m = 1 ∧ u = 3 ∧
    ∃ (τ : Type) (D : Spectrum V τ),
      (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v) ∧
      D.First (Harmonic.rate (ClassicalType.minimum 2 r 1 3)) ∧
      D.layer (Harmonic.rate (ClassicalType.minimum 2 r 1 3)) =
        (84:ℝ) • Band.product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) +
        (44:ℝ) • unitVector (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) ∧
      HasDerivAt (fun v => D.layer (Harmonic.rate (ClassicalType.minimum 2 r 1 3))
        (track f 1 2 v)) ((63-66)*Real.pi*√3/2) (1/3) := by
  obtain ⟨rfl,rfl⟩ := q.B_tie s h he
  haveI := s.compact
  obtain ⟨g,_⟩ := q.presentation s
  haveI := g.discrete
  haveI := g.full
  obtain ⟨τ,D,law,h₀,hp⟩ := q.bands s k
  exact ⟨rfl,rfl,τ,D,hp,law.first (weights h).attained.lower,
    grassmannian_level h law h₀,tied_derivative h law h₀⟩

theorem signed_four {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric E X) (k : HeatKernel E μ K)
    {ι : Type} [Fintype ι] {Q : ι → Factor V}
    {f : Fin (3+1) → V} {r l m : ℝ}
    (q : Restricted E X Q (half f)) (h : ClassicalType.Family r 0 l m f Q) (hl : 0 < l) :
    let a := Harmonic.rate (mixedCost 3 r 0 l m)
    let b := Harmonic.rate (doubled 3 r 0 l m)
    ∃ (τ : Type) (D : Spectrum V τ),
      (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v) ∧
      TypeA.Leading D (mixedCost 3 r 0 l m) (mixedSum r f) ∧
      (∀ d, d < b → (∀ x, D.layer d x = D.layer d 0) ∨ d = a) ∧
      Full.VanishBefore D (Full.center f) b ∧
      (∃ u v w : ℝ, 0 < u ∧ 0 ≤ v ∧ ∀ x, D.layer b x =
        (w + u * axesSum r f 2 x) + v*mixedSum r f x) ∧
      ∃ c, c < 0 ∧ Full.Gradient f (fderiv ℝ (D.layer b) (Full.center f)) c := by
  haveI := s.compact
  obtain ⟨g,_⟩ := q.presentation s
  haveI := g.discrete
  haveI := g.full
  obtain ⟨τ,D,law,_,hp⟩ := q.bands s k
  exact ⟨τ,D,hp,h.full_term (by decide) law,Full.only_mixed h hl law,
    Full.lower_gradients h hl law,Full.second_band h hl law,Full.second_gradient h hl law⟩

end SignedTests

section OrientedPlanes
open Grassmann MeasureTheory ClassicalType
open scoped Matrix.Norms.Frobenius

/-- §5. The two normalized matrix coefficients on oriented three-planes in nine dimensions. -/
theorem grassmann_moments {A B : Frame} (h : Stiefel A) (k : Stiefel B) :
    (∃ g : SO, g.val * axes 0 = A) ∧
    (Same A B ↔ project A = project B ∧ plucker A = plucker B) ∧
    (P (-A) B = -P A B ∧ U (-A) B = U A B) ∧
    ((∫ g : SO, P (g.val * A) B ∂probability) = 0 ∧
      (∫ g : SO, P (g.val * A) B ^ 2 ∂probability) = 1/84) ∧
    ((∫ g : SO, U (g.val * A) B ∂probability) = 0 ∧
      (∫ g : SO, U (g.val * A) B ^ 2 ∂probability) = 1/44) ∧
    (∫ g : SO, P (g.val * A) B * U (g.val * A) B ∂probability) = 0 :=
  ⟨h.reached,oriented h k,reversal A B,P_moments h k,U_moments h k,P_U _ k h⟩

omit [FiniteDimensional ℝ V] in
theorem grassmann_flat {f : Fin (2+1) → V} {r : ℝ} (h : Chart r f) (v w : V) :
    (Same (axes (entry r f v)) (axes (entry r f w)) ↔ v - w ∈ even f) ∧
    P (axes (entry r f v)) (axes 0) =
      Band.product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) v ∧
    U (axes (entry r f v)) (axes 0) =
      Band.unitVector (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) v :=
  ⟨periods h, terms v⟩

end OrientedPlanes

section ExceptionalTests
open Bundle Manifold MeasureTheory Riemann Exceptional
open scoped ContDiff Manifold RealInnerProductSpace
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric E X) (k : HeatKernel E μ K)
    {ι : Type} [Fintype ι] {Q : ι → Factor V}
    {n : ℕ} {a : Fin n → V} {r m : ℝ} {Λ : Submodule ℤ V}
    (t : ESeries n) (g : Exceptional.Diagram r a) (h : Exceptional.Restricted r m a Q)
include s k t g h

/-- §6, including the quotient forms. -/
theorem exceptional_tests (q : Riemann.Restricted E X Q Λ) :
    {t | Riemann.Good K t}.Finite ∧ Riemann.FixedRise K :=
  q.exceptional_classification s k t g h

theorem exceptional_orbits (q : Riemann.Restricted E X Q Λ) :
    ∃ (τ : Type) (D : Spectrum V τ) (_ : Finite (Harmonic.group Q)),
      (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v) ∧
      (Λ = lattice a ∨ Λ = maximal t.table a) ∧
      (Λ = lattice a → TypeA.Leading D (least t.table r a Q)
        (realSum Q (fundamental t.table r a t.table.first))) ∧
      (Λ = maximal t.table a → TypeA.Leading D (Harmonic.energy Q (axisVec r a t.table.θ))
        (realSum Q (axisVec r a t.table.θ))) := by
  haveI := s.compact
  obtain ⟨u,_,_,_,_,_⟩ := q.presentation s
  haveI := u.discrete
  haveI := u.full
  obtain ⟨τ,D,law,_,hp⟩ := q.bands s k
  haveI := Harmonic.group.finite law.form
  refine ⟨τ,D,inferInstance,hp,g.forms t.certified (Table.residues t) (g.central h law.form),?_,?_⟩
  · rintro rfl; exact g.base_term h t law
  rintro rfl; exact g.full_term h t law

theorem exceptional_point (q : Riemann.Restricted E X Q (maximal t.table a))
    {e : Ray n} (he : e.Valid t.table) (hn : e.total t.table < 0) :
    let v := e.point (weights t.table a)
    InCell (maximal t.table a) v ∧ ⟪axisVec r a t.table.θ,v⟫ = 1 ∧
    ∀ᶠ u in atTop, 0 < fderiv ℝ (fun y => K u (q.expo 0) (q.expo (q.J.axis y))) v v := by
  haveI := s.compact
  obtain ⟨b,_,_,_,_,_⟩ := q.presentation s
  haveI := b.discrete
  haveI := b.full
  obtain ⟨τ,D,law,_,hp⟩ := q.bands s k
  haveI := Harmonic.group.finite law.form
  obtain ⟨hc,hh,_,hs⟩ := g.radial h t law he hn
  refine ⟨hc,hh,?_⟩
  filter_upwards [hs,eventually_gt_atTop 0] with u hu hpos
  simp_rw [hp u hpos]
  exact hu
end ExceptionalTests

section TorusLemmas
open Bundle Manifold MeasureTheory Riemann Real Module
open scoped ContDiff Manifold RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric E X) (k : HeatKernel E μ K)
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : Flat L ≃ᵢ X) {x y z q : V}
include s k

/-- Every symmetric Riemannian realization has the same lifted probability kernel. -/
theorem torus_pull : Canonical (carry e.symm K) := by
  haveI := s.compact
  haveI := FlatLaw.compact L
  exact Canonical.pull e (s.canonical k)

theorem torus_gradient [MeasurableSpace V] [BorelSpace V] {t : ℝ} (ht : 0 < t) (p : V) :
    HasGradientAt (fun y => K t (e 0) (e (proj L y)))
      ((-ZLattice.covolume L volume / (2*t*(4*π*t)^((finrank ℝ V:ℝ)/2))) •
        ∑' z : L, exp (-‖p-(z:V)‖^2/(4*t)) • (p-(z:V))) p :=
  (torus_pull s k e).gradient ht p

theorem torus_slope (p v : V) :
    let d := fun t => fderiv ℝ (fun y => K t (e 0) (e (proj L y))) p v
    (∀ t,0 < t → d t = 0) ∨ {t | 0 < t ∧ d t = 0}.Finite ∧
    ((∀ᶠ t in 𝓝[>] 0,d t < 0) ∨ ∀ᶠ t in 𝓝[>] 0,0 < d t) ∧
    ((∀ᶠ t in atTop,d t < 0) ∨ ∀ᶠ t in atTop,0 < d t) := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  exact (torus_pull s k e).slope_zeros p v

include e in
theorem acute_triangle (hi : {t | Riemann.Good K t}.Infinite)
    (hp : ∀ p, Nearest L q p ↔ p = x ∨ p = y ∨ p = z)
    (hq : q ∈ affineSpan ℝ ({x,y,z} : Set V))
    (hx : 0 < ⟪y-x,z-x⟫) (hy : 0 < ⟪x-y,z-y⟫) (hz : 0 < ⟪x-z,y-z⟫) :
    dist x y = dist x z ∧ dist x y = dist y z :=
  (torus_pull s k e).acute (hi.mono fun _ ht => Riemann.Good.carry e.symm ht) hp hq hx hy hz

theorem acute_rise
    (hp : ∀ p, Nearest L q p ↔ p = x ∨ p = y ∨ p = z)
    (hq : q ∈ affineSpan ℝ ({x,y,z} : Set V))
    (hx : 0 < ⟪y-x,z-x⟫) (hy : 0 < ⟪x-y,z-y⟫) (hz : 0 < ⟪x-z,y-z⟫)
    (h : ¬(dist x y = dist x z ∧ dist x y = dist y z)) :
    ∃ u,Nearest L q u ∧ ∀ᶠ t in atTop,
      0 < fderiv ℝ (fun w => K t (e 0) (e (proj L w))) q (q-u) :=
  (torus_pull s k e).acute_rise hp hq hx hy hz h

include e in
theorem shortest_summand (hi : {t | Riemann.Good K t}.Infinite) {r : ℝ} (m : Minimum L r) :
    let S := Roots L r
    Split L (Submodule.span ℤ S) (L ⊓ (Submodule.span ℝ S)ᗮ.restrictScalars ℤ) ∧
    ADE.SumAt r (Submodule.span ℤ S) ∧
    ∀ x ∈ S,(∀ y ∈ S,Harmonic.reflect x y ∈ S) ∧
      (∀ y ∈ S,∃ n : ℤ,2*⟪x,y⟫ / ‖x‖^2 = n) ∧ (∀ z ∈ L,Harmonic.reflect x z ∈ L) :=
  (torus_pull s k e).shortest (hi.mono fun _ ht => Riemann.Good.carry e.symm ht) m

end TorusLemmas

section CompactEstimates
open Bundle Manifold MeasureTheory Riemann Real
open scoped ContDiff Manifold RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [CompactSpace X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include k

/-- §8. The local estimate of arbitrary order is uniform in both endpoints.
There is no homogeneity or symmetry hypothesis here. -/
theorem distant_chart (p : X) :
    ∃ U ∈ 𝓝 (chartAt E p p), IsOpen U ∧ U ⊆ (chartAt E p).target ∧
    ∀ (j : ℕ) (P : Set E), IsCompact P → P ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a : X, ∀ z ∈ P,
        ‖iteratedFDeriv ℝ j (K t a ∘ (chartAt E p).symm) z‖ ≤
          exp ((ε - dist a ((chartAt E p).symm z)^2)/(4*t)) := by
  obtain ⟨U,hp,ho,hs,_,hd⟩ := k.chart_decay p
  exact ⟨U,hp,ho,hs,hd⟩
end CompactEstimates

section CompactEstimates
open Bundle Manifold MeasureTheory Riemann Real
open scoped ContDiff Manifold RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X] [CompactSpace X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include k

/-- Equation (distant) in §8, with the Hilbert norm of the full covariant
tensor in the second variable and the stated uniform time threshold. -/
theorem distant (j : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 < t → t < T → ∀ a y : X,
      covariantNorm E (K t a) j y ≤ exp ((η - dist a y^2)/(4*t)) := by
  obtain ⟨T,hT,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (k.distant j η hη)
  exact ⟨T,hT,fun _ ht hl => h ⟨ht,hl⟩⟩

/-- The same estimate for components in any orthonormal basis. -/
theorem distant_frame (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y x : X, ∀ {ι : Type} [Fintype ι]
      (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) x)),
      Real.sqrt (∑ v : Fin n → ι, Levi.tensor (K t y) x (a ∘ v)^2) ≤
        exp ((δ - dist y x^2)/(4*t)) :=
  k.tensor_bound n δ hd
end CompactEstimates

section CoverKernel
open Bundle Manifold MeasureTheory Riemann
open scoped ContDiff Manifold RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

variable {p : X → Y}

variable [CompactSpace X] (c : LocalCover p)

variable [CompactSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure X} {ν : Measure Y}
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (k : HeatKernel E μ K) (l : HeatKernel F ν L)
    {t : ℝ}
include k l

/-- §8. Each pole lift has weight one over the number of lifts, even for
a nonnormal Riemannian covering. -/
theorem finite_cover (ht : 0 < t) (y : Y) (x : X) :
    letI := Fibre.count c y
    L t y (p x) = (Fintype.card (p ⁻¹' {y}) : ℝ)⁻¹ *
      ∑ u : p ⁻¹' {y}, K t u.val x :=
  (Fibre.average c k l ht y x).symm

end CoverKernel

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Classical in
/-- §8. The two-period condition suffices. The final implication records
the zero scalar of an active flat component. -/
theorem midpoint_scalars (hi : InfinitelyOften K)
    (h : ∀ y, Nearest Λ (mid z) y ↔ y = 0 ∨ y = z)
    (hm : InCell (corootSpan Q) z) :
    (∀ i, 0 < Curved.kappa Q i ∧ ∀ v ∈ block Q i,
      ∑ j ∈ Finset.univ.filter (linked Q i), ((Q j).m * ⟪(Q j).a,v⟫) • (Q j).a =
        Curved.kappa Q i • v) ∧
    (∀ v ∈ (curved Q)ᗮ, curvature Q v = 0) ∧
    ∃ r : ℝ, 0 ≤ r ∧ curvature Q z = r • z ∧
      (∀ i, z ∉ (block Q i)ᗮ → Curved.kappa Q i = r) ∧
      (z ∉ ((curved Q)ᗮ)ᗮ → 0 = r) :=
  q.midpoint s k hi h hm

/-- No minimality modulo the coroot lattice is needed for the Hessian identity. -/
theorem midpoint_hessian (hi : ArbitrarilyLate K)
    (h : ∀ y, Nearest Λ (mid z) y ↔ y = 0 ∨ y = z)
    (hv : ⟪v,z⟫ = 0) (t : ℝ) (ht : 0 < t) :
    second (fun w => K t (q.expo 0) (q.expo (q.J.axis w))) (mid z) v z = 0 :=
  q.midpoint_hessian s k hi h hv t ht

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k
open Module Real

/-- §8. Near every point of the open cell, the relative remainder is
uniformly O(t) in value, first derivative and second derivative. -/
theorem off_cut :
    ∃ c : ℝ, 0 < c ∧
    Tendsto (fun t => t^((finrank ℝ E : ℝ)/2) * K t (q.expo 0) (q.expo 0))
      (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    ∀ x : V, InCell Λ x → Single Λ x →
      ∃ C : ℝ, 0 < C ∧ ∃ U ∈ 𝓝 x, IsOpen U ∧ ∃ H : ℝ → V → ℝ,
        ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ U,
          K t (q.expo 0) (q.expo (q.J.axis y)) =
            c * t ^ (-(finrank ℝ E : ℝ)/2) * exp (-‖y‖^2 / (4*t)) * amp Q y * (1 + H t y) ∧
          ContDiffAt ℝ 2 (H t) y ∧ |H t y| + ‖fderiv ℝ (H t) y‖ +
            ‖fderiv ℝ (fderiv ℝ (H t)) y‖ ≤ C * t :=
  q.relative_off_cut s k

/-- §8, regular branch at the midpoint. These are limits after
subtracting the singular terms in the logarithmic derivatives and
in the normalized mixed derivative. -/
theorem branch_rate (hi : InCell Λ (mid z)) (hu : Single Λ (mid z))
    (hz : CentralValues Q z) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    (∀ v, Tendsto (fun t => (fderiv ℝ (log ∘ G t) (mid z) v + ⟪v,z⟫/(4*t) -
      ⟪curvature Q z,v⟫)/t) (𝓝[>] (0:ℝ)) (𝓝 (D v (correction Q G) (mid z)))) ∧
    (∀ u v, Tendsto (fun t => second (log ∘ G t) (mid z) u v + ⟪u,v⟫/(2*t))
      (𝓝[>] (0:ℝ)) (𝓝 (second (logAmp Q) (mid z) u v))) ∧
    ∀ v, ⟪v,z⟫ = 0 → Tendsto (fun t => second (G t) (mid z) v z / G t (mid z) +
      ‖z‖^2/(4*t) * ⟪curvature Q z,v⟫) (𝓝[>] (0:ℝ))
      (𝓝 (second (logAmp Q) (mid z) v z + ⟪curvature Q z,v⟫ * ⟪curvature Q z,z⟫ -
        ‖z‖^2/4 * D v (correction Q G) (mid z))) :=
  q.branch_rate s k hi hu hz

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Geometry

/-- The normalized mixed Hessian has a finite part at every two-period midpoint. -/
theorem mixed_rate (hz : z ≠ 0)
    (h : ∀ y, Nearest Λ (mid z) y ↔ y = 0 ∨ y = z)
    (hm : InCell (corootSpan Q) z) (hv : ⟪v,z⟫ = 0) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    ∃ r : ℝ, Tendsto (fun t => second (G t) (mid z) v z / G t (mid z) +
      ‖z‖^2/(4*t) * ⟪curvature Q z,v⟫) (𝓝[>] (0:ℝ)) (𝓝 r) :=
  q.mixed_rate s k hz h hm hv

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
include q s

/-- Compact product cover, preserving the exponential flat, roots and period lattice.
No heat-kernel or time assumption enters here. -/
theorem compact_product :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (a : V ≃ₗᵢ[ℝ] W) (m : CompactModel X P L),
      Nonempty (JacobiFrame.RootMatch Q P a) ∧ (∀ x, x ∈ Λ ↔ a x ∈ L) ∧
      (∀ x, q.expo (q.J.axis x) = m.p (m.axis (a x))) :=
  q.compact_product s

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
include s

attribute [local instance] CompactModel.metric MarkedProduct.metric UniversalLeaf.metric
open CompactModel

/-- The universal product at each pole, the deck isomorphism and distances to every lift. -/
theorem universal_product (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (m : CompactModel X P L),
      m.map (m.chart 0) = x ∧ LocalCover m.map ∧ SimplyConnectedSpace m.Space ∧
      PolarHeat.Joined m.Space ∧
      (∃ (_ : DiscreteTopology (periodsIn L (curved P)ᗮ)),
        IsZLattice ℝ (periodsIn L (curved P)ᗮ)) ∧
      (let u := m.leaf (flatIndex P L)
       Isometry u.axis ∧ Function.Surjective u.axis) ∧
      (∀ i : Index P L, i ≠ flatIndex P L →
        let u := m.leaf i
        CompactSpace u.N ∧ SimplyConnectedSpace u.N ∧ Irreducible u.N ∧
          Marked u.N (rootsIn P i.val) (corootSpan (rootsIn P i.val)) u.axis ∧
          Finite (CentralAction.centerGroup u.symmetry)) ∧
      (∀ a b : m.Space, dist a b ^ 2 = ∑ i, dist (a i) (b i) ^ 2) ∧
      (∀ a b : m.Space, m.map b = m.map a ↔ ∃ z ∈ L, m.move z a = b) ∧
      (∃ e : (L ⧸ (corootSpan P).comap L.subtype) ≃+ Additive m.deckGroup,
       ∀ z : L, ∀ a, (e (((corootSpan P).comap L.subtype).mkQ z)).toMul.val a = m.move z a) ∧
      (∀ v, ∀ z ∈ L, IsLeast ((fun w => ‖v-w‖) '' {w | w-z ∈ corootSpan P})
        (dist (m.chart v) (m.move z (m.chart 0)))) :=
  s.universal_at x

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include s k

attribute [local instance] MarkedProduct.metric

/-- The flat factor, with its actual pure period lattice. -/
theorem flat_product (x : X) (hi : InfinitelyOften K) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (r : Restricted E X P L)
      (b : MarkedProduct X P L (r.expo ∘ r.J.axis)),
      r.expo 0 = x ∧
        (let N := periodsIn L (curved P)ᗮ
         ∃ (_ : DiscreteTopology N) (_ : IsZLattice ℝ N),
           Nonempty (b.factor (MarkedProduct.flatPiece P L) ≃ᵢ Flat N)) :=
  s.flat_product k x hi

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Real
variable {i j : ι} {H : Submodule ℤ V}

/-- Exact signed coefficient of the divergent logarithmic derivative at a coupled cut (§9). -/
theorem cut_rate (hz : Outside Λ H z) (hq : compactPeriods Q Λ ≤ H)
    (hi : touched Q z i) (hl : 2 * ‖Deck.part Q z i‖^2 < ‖z‖^2) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    let ξ := Deck.part Q z i
    Tendsto (fun t => 2*t * fderiv ℝ (log ∘ G t) (cutPoint z ξ) (z-ξ))
      (𝓝[>] (0:ℝ)) (𝓝 (-(ratio z ξ * ‖z-ξ‖^2))) :=
  q.cut_rate s k hz hq hi hl

/-- Two minimizing radii with the same endpoint, including the good-time vanishing rule. -/
theorem cut_slopes (hz : Outside Λ H z) (hq : compactPeriods Q Λ ≤ H)
    (hi : touched Q z i) (hl : 2 * ‖Deck.part Q z i‖^2 < ‖z‖^2) {t : ℝ} (ht : 0 < t) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    let ξ := Deck.part Q z i
    let x := cutPoint z ξ
    let A := fderiv ℝ (G t) x (z-ξ)
    fderiv ℝ (G t) x ξ = 0 ∧
      HasDerivAt (fun u : ℝ => G t (u • x)) (ratio z ξ * A) 1 ∧
      HasDerivAt (fun u : ℝ => G t (u • (x-z))) (-(1-ratio z ξ) * A) 1 ∧
      (Good K t → A = 0) :=
  q.cut_slopes s k hz hq hi hl ht

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Real
variable {i j : ι} {H : Submodule ℤ V}

/-- All the geometry at once and an explicit fixed rising segment, for a quotient
that does not split into the proposed single-factor and pair subgroups (§9). -/
theorem coupled_cut (hf : curved Q = ⊤)
    (hn : Λ ≠ singlesAndPairs Q Λ) :
    {t | Good K t}.Finite ∧
    ∃ z, Outside Λ (singlesAndPairs Q Λ) z ∧
    ∃ i, Longest Q z i ∧ Deck.Location Q Λ (singlesAndPairs Q Λ) z i ∧
      let ξ := Deck.part Q z i
      let x := cutPoint z ξ
      let γ := fun u : ℝ => q.expo (q.J.axis (u • (x-z)))
      Geodesic ‖x-z‖ γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u => K t (γ 0) (γ u)) d 1 :=
  q.coupled_cut s k hf hn

/-- Proposition on the subgroup generated by single factors and equal-radius pairs (§9). -/
theorem singles (h : InfinitelyOften K) : Λ = singlesAndPairs Q Λ :=
  q.singles s k h

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Real
variable {i j : ι} {H : Submodule ℤ V}

/-- Exact graph, parity, splitting and dimension statements for the sphere blocks of §10. -/
theorem sphere_graph (hi : InfinitelyOften K) (ha : isolated Q i) :
    (∀ j ∈ Flips.component Q Λ i, isolated Q j ∧
      ‖axis Q i‖^2 = ‖axis Q j‖^2 ∧ (axis Q i ∈ Λ ↔ axis Q j ∈ Λ) ∧
      axis Q i - axis Q j ∈ Λ) ∧
    (∀ n : ι → ℤ, (∑ j ∈ Flips.component Q Λ i, n j • axis Q j) ∈ Λ ↔
      axis Q i ∈ Λ ∨ Even (∑ j ∈ Flips.component Q Λ i, n j)) ∧
    (∀ z ∈ Λ, Flips.project Q Λ i z ∈ Λ ∧ z - Flips.project Q Λ i z ∈ Λ) ∧
    (axis Q i ∉ Λ → ∀ j ∈ Flips.component Q Λ i, (Q i).m = (Q j).m ∧ (i ≠ j →
      ∀ y, Nearest Λ (mid (axis Q i + axis Q j)) y ↔ y = 0 ∨ y = axis Q i + axis Q j)) :=
  q.sphere_graph s k hi ha

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Real
variable {i j : ι} {H : Submodule ℤ V}

open ClassicalType ClassicalType.Spheres
variable {n : ℕ} {r u : ℝ} {f : Fin (n+1) → V}

/-- Spectrum and exact projection weights of an equal sphere block with all even flips.
The squared length r is (πR)², and u is the sphere dimension minus one. -/
theorem sphere_spectrum (h : ClassicalType.Weights r 0 u f Q) (hu : 0 < u)
    (hl : Λ = even f) :
    ∃ (τ : Type) (D : Spectrum V τ),
      (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v) ∧
      (∀ t, D.layer t ≠ 0 ↔ ∃ J, Aligned J ∧ level (n := n) r u J = t) ∧
      (∃ T, Pole r u f D T) ∧
      (∀ J : Fin (n+1) → ℕ, (Periodic (even f) (tensor r u f J) ↔ Aligned J) ∧
        tensor r u f J 0 = 1 ∧
        (∀ x i, tensor r u f J (x+f i) = (-1:ℝ)^(J i) * tensor r u f J x) ∧
        ∀ x, Free Q x → radialOp Q (tensor r u f J) x = -level r u J * tensor r u f J x) := by
  subst Λ
  haveI := s.compact
  obtain ⟨g,_⟩ := q.presentation s
  haveI := g.discrete
  haveI := g.full
  obtain ⟨τ,D,d,h₀,hk⟩ := q.bands s k
  exact ⟨τ,D,hk,Spheres.active h d,Spheres.projection h hu d h₀,
    fun J => ⟨aligned_periodic h.toChart hu,tensor_zero hu,
      tensor_shift h.toChart u J,fun _ hx => tensor_equation h hu d.form.toSimple J hx⟩⟩

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Harmonic ClassicalType ClassicalType.Spheres
variable {n : ℕ} {r u : ℝ} {f : Fin (n+1) → V} {i j : Fin (n+1)}

/-- All even-flip tensor layers and an explicit rising ray on the three-coordinate edge. -/
theorem sphere_terms (h : ClassicalType.Weights r 0 u f Q)
    (hu : 1 ≤ u) (hl : Λ = even f) (hn : 2 ≤ n)
    (hi : i ≠ 0) (hj : j ≠ 0) (he : i ≠ j) :
    ∃ (τ : Type) (D : Spectrum V τ),
      (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v) ∧
      Spheres.Formula r u f D ∧
      D.First (rate (ClassicalType.minimum n r 0 u)) ∧
      D.layer (rate (ClassicalType.minimum n r 0 u)) =
        quadraticTerm r u f + (if n = 2 ∧ u = 1 then linearTerm r u f else 0) ∧
      HasDerivAt (fun b : ℝ => D.layer (rate (ClassicalType.minimum n r 0 u))
        (f 0 + b • direction f i j)) (edgeSlope n u) (1/3:ℝ) ∧
      edgeSlope n u < 0 ∧
    ∀ᶠ b in 𝓝[<] (1/3:ℝ),
      let x := f 0 + b • direction f i j
      ∃ z ∈ ({0,f 0+f i,f 0+f j} : Set V), Nearest Λ x z ∧
        let γ := fun u : ℝ => q.expo (q.J.axis (u • (x-z)))
        Geodesic ‖x-z‖ γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
          ∀ᶠ t in atTop, ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u => K t (γ 0) (γ u)) d 1 :=
  q.sphere_terms s k h hu hl hn hi hj he

/-- The even-flip block of at least three equal spheres has only finitely many good times. -/
theorem sphere_failure (h : ClassicalType.Weights r 0 u f Q) (hu : 1 ≤ u) (hl : Λ = even f) (hn : 2 ≤ n) :
    {t | Good K t}.Finite ∧ FixedRise K := q.sphere_failure s k h hu hl hn

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Harmonic ClassicalType ClassicalType.Spheres

/-- The rotated two-sphere presentation and strict decrease for every positive time. -/
theorem sphere_pair {a : Fin 2 → V} {m : ℕ} (h : ClassicalType.Weights r 0 (m:ℝ) a Q)
    (hm : 0 < m) (hl : Λ = even a) :
    ClassicalType.Chart (2*r) (Spheres.turn a) ∧ Λ = cube (Spheres.turn a) ∧
    (∀ u v, entry r a (Spheres.point a u v) 0 = u+v ∧ entry r a (Spheres.point a u v) 1 = u-v ∧
      jac Q (fun i => Module.finrank ℝ (q.J.root i)) (Spheres.point a u v) =
        |Real.sin (Real.pi*(u+v)) * Real.sin (Real.pi*(u-v))| ^ m) ∧
    (∀ T, SignedAxes (Spheres.turn a) T →
      ∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis (T v))) =
        K t (q.expo 0) (q.expo (q.J.axis v))) ∧ Strict K := q.sphere_pair s k h hm hl

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Harmonic ClassicalType Deck.Flips
variable {i : ι}

/-- Criterion on an entire connected block directly from the pair-flip graph. -/
theorem sphere_component (h : curved Q = ⊤) (ha : isolated Q i)
    (hc : ∀ j, Together Q Λ i j) (hs : axis Q i ∉ Λ) (hn : 2 ≤ Fintype.card ι) :
    Equivalent K (Fintype.card ι = 2 ∧ ∀ j, (Q j).m = (Q i).m) ∧
    ((3 ≤ Fintype.card ι ∧ ∀ j, (Q j).m = (Q i).m) →
      {t | Good K t}.Finite ∧ FixedRise K) :=
  ⟨q.component_rule s k h ha hc hs hn,fun h' => q.large_component s k h ha hc hs h'.1 h'.2⟩

omit q s k [FiniteDimensional ℝ V] in
/-- The map from the dual of a D₄ lattice onto the original lattice. -/
theorem four_similarity {b : Fin 4 → V} {r : ℝ} (h : ClassicalType.Chart r b) :
    ∃ T : V ≃ₗ[ℝ] V, (∀ i, T (b i) = r • ClassicalType.blocks b i) ∧
      (∀ x, ‖T x‖ ^ 2 = 2 * r^2 * ‖x‖ ^ 2) ∧ (∀ x, integerOn (even b) x ↔ T x ∈ even b) :=
  h.dual_similarity

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Stratum Real Geometry Module

/-- The two-term off-cut formula with one C² bound on each compact set. -/
theorem off_coefficient :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    ∃ c : ℝ, 0 < c ∧
    Tendsto (fun t => t^((finrank ℝ E : ℝ)/2) * K t (q.expo 0) (q.expo 0))
      (𝓝[>] (0:ℝ)) (𝓝 c) ∧
    ∀ S : Set V, IsCompact S → (∀ y ∈ S, InCell Λ y ∧ Single Λ y) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ S,
      G t y = c * t ^ (-(finrank ℝ E : ℝ)/2) * exp (-‖y‖^2 / (4*t)) * amp Q y *
        (1 + t * correction Q G y + offError Q G t y) ∧
      ContDiffAt ℝ ∞ (correction Q G) y ∧ ContDiffAt ℝ 2 (offError Q G t) y ∧
      |offError Q G t y| + ‖fderiv ℝ (offError Q G t) y‖ +
        ‖fderiv ℝ (fderiv ℝ (offError Q G t)) y‖ ≤ C * t^2 :=
  q.off_coefficient s k

omit q in
/-- The uniform logarithmic heat asymptotic, also at the cut locus. -/
theorem varadhan :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y,
      |4*t * Real.log (K t x y) + dist x y ^ 2| < ε := s.varadhan k

/-- Lemma 11.1 in the unscaled variables. The sign at each unit wall allows either root orientation. -/
theorem face_expansion (hs : SimplyConnectedSpace X) (a d : V)
    (h : ∀ i, |⟪(Q i).a,a⟫| ≤ 1)
    (ht : ∀ i, ⟪(Q i).a,a⟫ = 0 ∨ |⟪(Q i).a,a⟫| = 1 → ⟪(Q i).a,d⟫ = 0) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    let M₁ := ∑ i ∈ walls Q a, (Q i).m
    ∃ (c C δ τ : ℝ) (b : ℝ → ℝ) (H : ℝ → ℝ → ℝ), 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < τ ∧
      (∀ s : ℝ, |s| < δ → ContDiffAt ℝ ∞ b s ∧ ∀ t ∈ Set.Ioo (0:ℝ) τ,
        G t (a+s • d) = c * t^(-((finrank ℝ E : ℝ) + M₁)/2) * exp (-‖a+s • d‖^2/(4*t)) *
          faceAmp Q a (a+s • d) * (1 + t*b s + H t s) ∧
        ContDiffAt ℝ 1 (H t) s ∧ |H t s| ≤ C*t^2 ∧ |deriv (H t) s| ≤ C*t^2) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (fun s : ℝ => correction Q G
        ((1-ε) • (a+s • d))) 0) ∧
      Tendsto (fun ε : ℝ => deriv (fun s : ℝ => correction Q G ((1-ε) • (a+s • d))) 0)
        (𝓝[>] 0) (𝓝 (deriv b 0 + ∑ i ∈ walls Q a, (Q i).m * ⟪(Q i).a,a⟫ * mixedLog Q a d (Q i).a)) :=
  q.face_expansion s k hs a d h ht

/-- The same coefficient as in the expansion, expressed with the trace of the contracted Hessian. -/
theorem face_trace [MeasurableSpace V] [BorelSpace V] (hs : SimplyConnectedSpace X)
    (a d : V) (he : Line Q a d) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    ∃ m : LocalData Q G a d, ∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
      Expansion (fun t s => scaledFace Q G a d t s / (c * amp Q (a+s • d))) (fun _ => 1) b ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ s in 𝓝 (0:ℝ),
        let x := (1-ε) • (a+s • d)
        0 < BF Q a x ∧ b s =
        (1-ε) * Riemann.correction Q G x +
        ε * (∫ r : ℝ in (0:ℝ)..1, m.a.potential (s • d + r • (x-a - s • d))) +
        ε*(1-ε)*traceBF Q a x / BF Q a x := by
  intro G
  have h := q.star_flow s k ((q.simply_iff s).mp hs)
  obtain ⟨m⟩ := localize h he
  obtain ⟨c,b,hc,hb,-⟩ := Stratum.formula h he
  exact ⟨m,c,b,hc,hb,m.trace_formula hc hb⟩

end FlatCoordinates

section FaceMoments
open Riemann Stratum Geometry MeasureTheory Real
open scoped ContDiff RealInnerProductSpace
variable [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι]
    {Q : ι → Factor V} {G : ℝ → V → ℝ}

/-- The centered weighted Gaussian in the proof of Lemma 11.1. -/
theorem face_covariance (h : StarFlow Q G) (a : V) :
    (∀ v, (∀ i ∈ thru Q a, ⟪(Q i).a,v⟫ = 0) → covariance Q a v = v) ∧
    (∀ t, 0 < t → (∫ x, tilted Q a t x) = t^(depth Q a) * μ0 Q a ∧
      0 < (∫ x, tilted Q a t x) ∧
      (∀ f : V → ℝ, Function.Odd f → (∫ x, tilted Q a t x * f x) = 0) ∧
      ∀ v w : V, (∫ x, tilted Q a t x * (⟪v,x⟫ * ⟪w,x⟫)) / (∫ x, tilted Q a t x) =
        2*t * ⟪covariance Q a v,w⟫) ∧
    ∀ B : Form V, moment2 Q a B =
      2 * μ0 Q a * LinearMap.trace ℝ V ((covariance Q a).comp (raised B)) := by
  refine ⟨fun _ hv => covariance_fixed h hv,fun t ht => ⟨tilted_mass Q a ht,?_,
    fun _ hf => tilted_odd Q a ht hf,tilted_covariance h a ht⟩,covariance_trace h a⟩
  rw [tilted_mass Q a ht]
  exact mul_pos (rpow_pos_of_pos ht _) (μ0_pos h a)

end FaceMoments

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k


open Stratum Real Geometry Module

/-- The local comparison integral, Gaussian normalization and residual in Lemma 11.1. -/
theorem whole_face [MeasurableSpace V] [BorelSpace V] (hs : SimplyConnectedSpace X)
    (a d : V) (he : Line Q a d) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    ∃ m : LocalData Q G a d,
      (∀ᶠ x in 𝓝 (0:V), Harmonic.jac Q (fun i => mult (Q i)) (a+x) =
        π^(height Q Finset.univ) * m.a.h x ^ 2 * whole Q a x) ∧
      (∀ᶠ x in 𝓝 (0:V), ∀ t, 0 < t → HasDerivAt (fun u => m.a.U G u x)
        (L₀ Q a (m.a.U G t) x + m.a.potential x * m.a.U G t x) t) ∧
      0 < wholeMass Q a ∧
      (∀ u, 0 < u → ∀ r,
        (∫ x, whole Q a x * gaussian Q a d u r x) = 1 ∧
        ∀ x, HasDerivAt (fun t => gaussian Q a d t r x) (L₀ Q a (gaussian Q a d u r) x) u ∧
          let f := fun t z => gaussian Q a d t r z * m.a.B d t r z
          HasDerivAt (fun t => f t x)
            (L₀ Q a (f u) x + m.a.potential x * f u x -
              u^2 * gaussian Q a d u r x * m.a.rest d (r,x)) u) ∧
      (∀ᶠ r in 𝓝 (0:ℝ), ∀ t, 0 < t →
        Tendsto (fun u => m.full t u r) (𝓝[>] 0) (𝓝 (m.a.U G t (r • d)))) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ),
        RelativeError (fun t r => P Q a d t r * m.a.U G t (r • d))
          (fun t r => P Q a d t r * m.full t (ε*t) r) :=
  q.whole_face s k hs a d he

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Stratum Real Geometry Module ClassicalType

/-- Section 12, the logarithmic slope on a perpendicular edge, and the rational-part test. -/
theorem first_amplitude (hs : SimplyConnectedSpace X) (a d : V)
    (he : Line Q a d) (ho : ⟪a,d⟫ = 0) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    let z := ∑ i ∈ varying Q a, ((Q i).m / 2 * ⟪(Q i).a,d⟫) * fSlope ⟪(Q i).a,a⟫
    Tendsto (fun t => fderiv ℝ (G t) a d / G t a) (𝓝[>] 0) (𝓝 z) ∧
      ∀ u v : ι → ℚ, (∀ i ∈ varying Q a, (u i:ℝ) = ⟪(Q i).a,a⟫) →
        (∀ i ∈ varying Q a, (v i:ℝ) = (Q i).m / 2 * ⟪(Q i).a,d⟫) →
        ∑ i ∈ varying Q a, v i / u i ≠ 0 → z ≠ 0 := by
  dsimp only
  rw [← he.log_value]
  exact ⟨first_log (q.star_flow s k ((q.simply_iff s).mp hs)) he ho,he.rational_test⟩

/-- The cancellation case, including the coefficient at every off-cut point,
the shift and the first nonzero term in the tangential logarithmic derivative. -/
theorem cancellation (hs : SimplyConnectedSpace X) {r : ℝ} {f : Fin 3 → V}
    (hf : Chart r f) (hr : Rows Q (rescale r ∘ f) 2 0 1) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    let x := point f 1 2
    let d := direction f 1 2
    (∀ y, ClassicalType.Star Q y → Riemann.correction Q G y =
      14*π^2/r + transportSum Q y) ∧
    Line Q x d ∧ ampSlope Q x d = 0 ∧ Stratum.shift Q x d = 0 ∧
    (∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
      Expansion (fun t s => scaledFace Q G x d t s / (c * amp Q (x+s • d))) (fun _ => 1) b ∧
      deriv b 0 = (405/4 - 27*√3/4*π - 6*π^2) / r ∧ 0 < deriv b 0) ∧
    Tendsto (fun t => (fderiv ℝ (G t) x d / G t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 ((405/4 - 27*√3/4*π - 6*π^2) / r)) :=
  q.cancellation s k hs hf hr

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Stratum Real

variable {n : ℕ} {r m : ℝ}

/-- The type A edge of Section 4. -/
theorem cyclic_short (hs : SimplyConnectedSpace X) {e : Fin n → V}
    (a : TypeA.Family r m e Q) {i j : Fin n} (hij : i ≠ j) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    let u := 1/((n:ℝ)-1)
    let q := TypeA.point e i j
    let d := TypeA.direction e j
    let z := m * n * (((n:ℝ)-2)*fSlope u - fSlope (1-u)) / 2
    (0 < ∑ k ∈ varying Q q, (Q k).m / 2 * ⟪(Q k).a,d⟫ / ⟪(Q k).a,q⟫) ∧ z < 0 ∧
      Tendsto (fun t => fderiv ℝ (G t) q d / G t q) (𝓝[>] 0) (𝓝 z) :=
  a.first_slope (q.star_flow s k ((q.simply_iff s).mp hs)) hij

/-- The signed edge of Section 5, including the zero criterion. -/
theorem signed_short (hs : SimplyConnectedSpace X) {f : Fin (n+1) → V} {l : ℝ}
    (a : ClassicalType.Family r l 0 m f Q) (hn : 2 ≤ n) (hd : n = 3 → 0 < l) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    let q := ClassicalType.point f 1 2
    let d := ClassicalType.direction f 1 2
    let z := (2*m*((n:ℝ)-3)+l)/2 * (2*fSlope (1/3) - fSlope (2/3))
    Tendsto (fun t => fderiv ℝ (G t) q d / G t q) (𝓝[>] 0) (𝓝 z) ∧
      (z = 0 ↔ n = 2 ∧ l = 2*m) :=
  a.first_slope (q.star_flow s k ((q.simply_iff s).mp hs)) hn hd

open Exceptional

/-- The actual chord directions in Section 6. -/
theorem exceptional_short (hs : SimplyConnectedSpace X) {a : Fin n → V}
    (t : ESeries n) (d : Diagram r a) (h : Exceptional.Restricted r m a Q) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    let T := t.table
    let w := weights T a
    let q := T.e.point w
    let v := chord T w
    let z := ((T.e.c:ℝ)*T.e.b)⁻¹ * (m * earlySum T.e T.roots / 2)
    (∑ i ∈ varying Q q, ⟪(Q i).a,v⟫ / ⟪(Q i).a,q⟫) = rationalRoots T ∧
      z ≠ 0 ∧ Tendsto (fun t => fderiv ℝ (G t) q v / G t q) (𝓝[>] 0) (𝓝 z) :=
  ⟨t.certified.rational_value d h,t.certified.first_slope d h
    (q.star_flow s k ((q.simply_iff s).mp hs))⟩

omit q s k in
theorem exceptional_rational : rationalRoots E6 = -125/12 ∧ rationalRoots E7 = 351/20 ∧
    rationalRoots E8 = -1312/105 := rational_values

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Real Geometry Module

theorem central_cut {H : Submodule ℤ V} {Z B : ℝ} (hr : CutRow Q Λ H Z B) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    B < Z ∧ {t | Good K t}.Finite ∧ ∃ (z : V) (i : ι),
      let ξ := Deck.part Q z i
      let x := cutPoint z ξ
      let γ := fun u : ℝ => q.expo (q.J.axis (u • (x-z)))
      Outside Λ H z ∧ ‖z‖^2 = Z ∧ 2*‖ξ‖^2 = B ∧ touched Q z i ∧
      (∀ w ∈ H, 2*⟪z,w⟫ ≤ ‖w‖^2 ∧ 2*⟪ξ,w⟫ ≤ ‖w‖^2) ∧
      (∀ t, Good K t → fderiv ℝ (G t) x (z-ξ) = 0) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (G t) x (z-ξ) < 0) ∧
      Tendsto (fun t => 2*t * fderiv ℝ (log ∘ G t) x (z-ξ))
        (𝓝[>] (0:ℝ)) (𝓝 (-(ratio z ξ * ‖z-ξ‖^2))) ∧
      Geodesic ‖x-z‖ γ ∧ Segment γ ∧ 0 < dist (γ 0) (γ 1) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun u => K t (γ 0) (γ u)) d 1 :=
  q.central_cut s k hr

omit k [MeasurableSpace X] [BorelSpace X]

open TypeA in
theorem cyclic_row {n : ℕ} {e : Fin n → V} {r m : ℝ}
    (h : TypeA.Family r m e Q) (hp : 1 < index e Λ) (hl : index e Λ < n)
    (he : n = 4 → index e Λ ≠ 2) :
    let k := n/index e Λ
    CutRow Q Λ (coroots e) (r*((k:ℝ)*((n:ℝ)-k)/n)) r := by
  obtain ⟨g,_,_,hc,_⟩ := q.presentation s
  letI := g.discrete
  exact h.cut_row hc.central hp hl he

open ClassicalType in
theorem signed_rows {n : ℕ} {f : Fin (n+1) → V} {r u l m : ℝ}
    (h : ClassicalType.Family r u l m f Q) :
    let Z := r*((n:ℝ)+1)/4
    (2 ≤ n → 0 < l → Λ = half f → CutRow Q Λ (cube f) Z (r/2)) ∧
    (4 ≤ n → l = 0 → Λ = half f → CutRow Q Λ (cube f) Z r) ∧
    (4 ≤ n → l = 0 → ¬Λ ≤ cube f → ¬cube f ≤ Λ → CutRow Q Λ (even f) Z r) ∧
    ∀ z ∈ cube f, InCell (even f) z → z ≠ 0 → ∃ i, z = f i ∨ z = -f i := by
  obtain ⟨g,_,_,hc,_⟩ := q.presentation s
  letI := g.discrete
  exact ⟨h.double_cut hc.central,h.full_cut hc.central,h.intermediate_cut hc.central,
    fun _ => h.signed_unit⟩

open Exceptional in
theorem exceptional_rows {r m : ℝ} :
    (∀ a : Fin 6 → V, Diagram r a → Exceptional.Restricted r m a Q →
      Λ = maximal E6 a → CutRow Q Λ (lattice a) (r*4/3) r) ∧
    (∀ a : Fin 7 → V, Diagram r a → Exceptional.Restricted r m a Q →
      Λ = maximal E7 a → CutRow Q Λ (lattice a) (r*3/2) r) := by
  obtain ⟨g,_,_,_,_⟩ := q.presentation s
  letI := g.discrete
  exact ⟨fun _ d => d.cut_six,fun _ d => d.cut_seven⟩

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k

open Real Geometry Module

theorem contact_logs {x : V} {S : Finset V}
    (h : Location Λ (compactPeriods Q Λ) x S) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    (∀ v : V, Tendsto (fun t => 2*t * fderiv ℝ (log ∘ G t) x v)
      (𝓝[>] (0:ℝ)) (𝓝 ((∑ c ∈ S, -⟪x-c,v⟫ * amp Q (x-c)) / ∑ c ∈ S, amp Q (x-c)))) ∧
    ∀ v : V, (∀ c ∈ S, ⟪x-c,v⟫ = 0) →
      Tendsto (fun t => fderiv ℝ (log ∘ G t) x v)
        (𝓝[>] (0:ℝ)) (𝓝 ((∑ c ∈ S, amp Q (x-c) * ampSlope Q (x-c) v) / ∑ c ∈ S, amp Q (x-c))) :=
  q.contact_logs s k h

open TypeA in
theorem weight_triangle {n : ℕ} {e : Fin n → V} {r m : ℝ} {i j : Fin n}
    (h : TypeA.Family r m e Q) (hL : Λ = weights e) (hij : i ≠ j) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    let x := triangle e i j
    let b := ((n:ℝ)-1)*(((n:ℝ)-1)/((n:ℝ)+1))^(n-2)
    x = (1/(n:ℝ)) • e i + ((1-1/(n:ℝ))/2) • (e i+e j) ∧
    (∀ u v, ⟪root r e u v,x⟫ < 1) ∧
    (∀ z, Nearest Λ x z ↔ z = 0 ∨ z = e i ∨ z = e i + e j) ∧
    (∀ z, Nearest Λ x z → InCell (coroots e) (x-z) ∧ Single (coroots e) (x-z)) ∧
    (∃ z ∈ Λ, ‖x‖ < ‖x-z‖ ∧ InCell (coroots e) (x-z) ∧ ¬Single (coroots e) (x-z)) ∧
    (amp Q (x-e i) / amp Q x = b ^ (m/2) ∧ 1 < b ∧ 1 < b ^ (m/2) ∧ 2/((n:ℝ)-1) < 1) ∧
    (∀ c, Nearest Λ x c → ∀ t, Good K t →
      HasDerivAt (fun u : ℝ => G t (u • (x-c))) 0 1) ∧ {t | Good K t}.Finite ∧
    ∃ c, Nearest Λ x c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ d : ℝ, d ≠ 0 ∧
      HasDerivAt (fun u : ℝ => G t (u • (x-c))) d 1 :=
  q.weight_triangle s k h hL hij

theorem sphere_edge_limit {i j l : ι} (h : curved Q = ⊤) (ha : isolated Q i)
    (hc : ∀ b, Flips.Together Q Λ i b) (hs : axis Q i ∉ Λ)
    (hm : ∀ b, (Q b).m = (Q i).m) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (∀ᶠ u in 𝓝 (1/3:ℝ), ∀ c,
      (Nearest Λ (forkPath Q i j l u) c ↔ c = 0 ∨ c = axis Q i + axis Q j ∨
        c = axis Q i + axis Q l) ∧
      (Nearest Λ (forkPath Q i j l u) c →
        InCell (compactPeriods Q Λ) (forkPath Q i j l u-c) ∧
        Single (compactPeriods Q Λ) (forkPath Q i j l u-c) ∧
        ∃ σ : Equiv.Perm ι, ∀ a, (Q a).m = (Q (σ a)).m ∧
          |⟪(Q a).a,forkPath Q i j l u-c⟫| = |⟪(Q (σ a)).a,forkPath Q i j l u⟫|)) ∧
    let F := fun t u => K t (q.expo 0) (q.expo (q.J.axis (forkPath Q i j l u)))
    let B := (Q i).m / 2 * (2*fSlope (1/3) - fSlope (2/3))
    (∀ t, Good K t → HasDerivAt (F t) 0 (1/3)) ∧
    Tendsto (fun t => deriv (log ∘ F t) (1/3)) (𝓝[>] (0:ℝ)) (𝓝 B) ∧ B < 0 ∧
    {t | Good K t}.Finite :=
  q.sphere_edge_limit s k h ha hc hs hm hij hil hjl

end FlatCoordinates

section FlatCoordinates
open Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k


omit k [MeasurableSpace X] [BorelSpace X]

theorem B_choices {r m u : ℝ} {f : Fin (2+1) → V}
    (a : ClassicalType.Family r u 0 m f Q) (hu : 0 < u) :
    (m = 1 ∧ ∃ n : ℕ, 0 < n ∧ (n:ℝ) = u) ∨ (m = 2 ∧ u = 2) :=
  q.B_choices s a hu

theorem central_minimum (hz : z ∈ Λ) :
    let S := {y | y-z ∈ corootSpan Q ∧ InCell (corootSpan Q) y}
    S.Finite ∧ ∀ x, InCell (corootSpan Q) x →
      IsLeast ((fun y => ‖x-y‖^2/2) '' S) (cost (corootSpan Q) z x) :=
  q.class_minimum s hz

end FlatCoordinates

section RealThreePlanes
open Real Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k


omit k [MeasurableSpace X] [BorelSpace X]


theorem oriented_grassmann {ρ : ℝ} {n : ℕ} {c : Fin (2+1) → V}
    (a : ClassicalType.Family ρ n 0 1 c Q) (hn : 0 < n)
    (hl : Λ = ClassicalType.even c) :
    ∃ L : q.J.E ≃ₗ[ℝ] ThreePlane.Tangent n,
      ThreePlane.Describes (π^2 * ρ⁻¹) q.expo L ∧
      ∀ x, L (q.J.axis x) = ThreePlane.axes n (fun i => π * ClassicalType.entry ρ c x i) :=
  q.oriented_grassmann s a hn hl

end RealThreePlanes

section BiInvariant
open Real Bundle Manifold MeasureTheory Riemann Deck
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {z v : V}
include q s k


omit k [MeasurableSpace X] [BorelSpace X]


theorem double_group {ρ : ℝ} {c : Fin (2+1) → V}
    (a : ClassicalType.Family ρ 2 0 2 c Q) :
    ∃ _ : Group X, LieGroup 𝓘(ℝ,E) ∞ X ∧ (1:X) = q.expo 0 ∧
      (∀ x : X, Isometry (fun z => x * z)) ∧ (∀ x : X, Isometry (fun z => z * x)) :=
  q.double_group s a

end BiInvariant

section RotationExamples
open Riemann RotationGroup MeasureTheory Manifold Bundle
open scoped Matrix.Norms.Frobenius Manifold ContDiff
attribute [local instance] RotationGroup.euclidean

/-- The §10 counterexample at a common scale. Spin k Y includes the actual
two-sheeted Lie group projection to SO(8+k) with its induced Frobenius metric. -/
theorem spin_examples :
    ∃ (Y Z : Type) (_ : MetricSpace Y) (_ : MetricSpace Z)
      (_ : ChartedSpace (SpinTangent 0) Y) (_ : ChartedSpace (SpinTangent 1) Z)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,SpinTangent 0) y))
      (_ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,SpinTangent 1) z))
      (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : MeasurableSpace Z) (_ : BorelSpace Z)
      (μ : Measure Y) (ν : Measure Z) (K : ℝ → Y → Y → ℝ) (H : ℝ → Z → Z → ℝ),
      Spin 0 Y ∧ Spin 1 Z ∧ HeatKernel (SpinTangent 0) μ K ∧ HeatKernel (SpinTangent 1) ν H ∧
      Strict K ∧ {t | Good H t}.Finite ∧ FixedRise H ∧ AllFlats Y ∧ AllFlats Z ∧
      ∀ (S : Set Y) (T : Set Z), MaximalFlat S → MaximalFlat T → Nonempty (S ≃ᵢ T) :=
  RotationGroup.spin_pair

variable {n : ℕ} [ChartedSpace (Alg (Row n 0)) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg (Row n 0)) x)]
    {a : X ≃ SO (Row n 0)}
    {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    {p : Y → X} {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {Z : Type} [MetricSpace Z] [ChartedSpace B Z]
    [RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,B) z)]
    [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z} {K : ℝ → Z → Z → ℝ}

/-- Match any symmetric quotient of Spin(2r) to the actual matrix group.
Here n is r-1. -/
theorem even_forms (m : Model a) (hn : 3 ≤ n)
    (u : Riemann.Symmetric T Y) [SimplyConnectedSpace Y] (c : LocalCover p)
    (v : Riemann.Symmetric B Z) {r : Y → Z} (g : LocalCover r) (h : HeatKernel B μ K) :
    Equivalent K (n = 3 ∨ Nonempty (X ≃ᵢ Z)) ∧
    (¬(n = 3 ∨ Nonempty (X ≃ᵢ Z)) → {t | Good K t}.Finite ∧ FixedRise K) ∧
    (n ≠ 3 → Strict K → ∃! e : X ≃ᵢ Z, ∀ y, e (p y) = r y) := by
  simpa only [eq_self,and_true,ne_eq] using m.forms hn u c v g h

theorem projective (m : Model a) (hn : 3 ≤ n) (v : Riemann.Symmetric B Z)
    {r : X → Z} (c : Projective a r) (h : HeatKernel B μ K) :
    Equivalent K (n = 3) ∧ (n ≠ 3 → {t | Good K t}.Finite ∧ FixedRise K) :=
  m.projective_heat hn v c h
end RotationExamples

section ExceptionalExamples
open Riemann RotationGroup Seven Manifold Bundle
open scoped Matrix.Norms.Frobenius Manifold ContDiff Classical
attribute [local instance] RotationGroup.euclidean

set_option maxHeartbeats 600000 in
/-- The two compact E₇ groups. The domain and codomain have the same
restricted roots of multiplicity two. The covering kernel is the full
center, and each intrinsic heat kernel has a fixed rise at late times. -/
theorem exceptional_examples :
    ∃ (X : Type) (_ : MetricSpace X) (_ : ChartedSpace (alg Seven.axis) X)
      (_ : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,alg Seven.axis) x))
      (Y : Type) (_ : MetricSpace Y) (T : Type) (_ : NormedAddCommGroup T)
      (_ : InnerProductSpace ℝ T) (_ : FiniteDimensional ℝ T) (_ : ChartedSpace T Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y))
      (_ : Group X) (_ : Group Y) (p : X →* Y),
      Symmetric (alg Seven.axis) X ∧ Symmetric T Y ∧
      LieGroup 𝓘(ℝ,alg Seven.axis) ∞ X ∧ LieGroup 𝓘(ℝ,T) ∞ Y ∧
      (∀ x : X, Isometry (fun y => x * y)) ∧ (∀ x : X, Isometry (fun y => y * x)) ∧
      (∀ x : Y, Isometry (fun y => x * y)) ∧ (∀ x : Y, Isometry (fun y => y * x)) ∧
      SimplyConnectedSpace X ∧ ¬ SimplyConnectedSpace Y ∧ ¬ Nonempty (X ≃ᵢ Y) ∧
      LocalCover p ∧ p.ker = Subgroup.center X ∧ (∀ y, Nat.card {x // p x = y} = 2) ∧
      Nonempty (Riemann.Restricted (alg Seven.axis) X (frequencies Seven.axis) (Exceptional.lattice (axes Seven.axis))) ∧
      Nonempty (Riemann.Restricted T Y (frequencies Seven.axis) (Exceptional.maximal Exceptional.E7 (axes Seven.axis))) ∧
      (Module.finrank ℝ (alg Seven.axis) = 133 ∧ Irreducible X ∧ Fails (alg Seven.axis) X) ∧
      (Module.finrank ℝ T = 133 ∧ Irreducible Y ∧ Fails T Y) :=
  Seven.both Seven.diagram

end ExceptionalExamples

section MetricConventions

open Riemann Bundle Manifold MeasureTheory
open scoped Manifold ContDiff

/-- Multiplying every distance by c scales heat time by c squared.
Both kernels are relative to probability volume. -/
theorem scaling {Y : Type} [MetricSpace Y] [CompactSpace Y]
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (e : X ≃ₜ Y) {c : ℝ} (hc : 0 < c) (hd : ∀ x y, dist (e x) (e y) = c * dist x y)
    (k : Canonical K) (l : Canonical L) :
    (∀ t, 0 < t → ∀ x y, K t x y = L (c^2*t) (e x) (e y)) ∧
    (∀ t, 0 < t → (Good K t ↔ Good L (c^2*t))) ∧
    (Strict K ↔ Strict L) ∧ (FixedRise K ↔ FixedRise L) :=
  Walk.Rescales.compare ⟨hc,hd⟩ k l

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : HeatKernel V μ K)
include k

/-- All tests can be based at one arbitrary pole. A bad time admits a
strictly rising open subinterval. A fixed late rise gives one geodesic
and endpoint, with a neighborhood that may depend on the time. -/
theorem prescribed_pole (s : Symmetric V X) (o : X) :
    (∀ t, Good K t ↔ 0 < t ∧ ∀ γ : ℝ → X, γ 0 = o → Segment γ →
      AntitoneOn (fun u => K t o (γ u)) (Set.Icc (0:ℝ) 1)) ∧
    (Strict K ↔ ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, γ 0 = o → Segment γ → 0 < dist o (γ 1) →
      StrictAntiOn (fun u => K t o (γ u)) (Set.Icc (0:ℝ) 1)) ∧
    (∀ t, 0 < t → ¬Good K t →
      ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
        ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ ∀ u ∈ Set.Ioo l r,
          ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t o (γ a)) d u) ∧
    (FixedRise K →
      ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
        ∃ T > (0:ℝ), ∀ t ≥ T, ∀ᶠ u in 𝓝 (1:ℝ),
          ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t o (γ a)) d u) :=
  ⟨s.good_at k o,s.strict_at k o,fun _ => s.interval_at k o,s.rise_at k o⟩

variable [IsManifold 𝓘(ℝ,V) ∞ X] [IsRiemannianManifold 𝓘(ℝ,V) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [CompactSpace X]

/-- Appendix B. The first-order formula, uniform convergence for continuous
data, and both limits recovering the heat kernel on a compact homogeneous
manifold. The action is classical evolution with the given initial data. -/
theorem Gaussian_normalization (h : ∀ x y : X, ∃ e : X ≃ᵢ X, e x = y) :
    (∀ f : X → ℝ, Twice V f → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s : ℝ, 0 ≤ s → ∀ p,
        |Walk.step μ t (action μ K f s) p - action μ K f s p -
          t * laplacian V (action μ K f s) p| ≤ t*ε) ∧
    (∀ f : X → ℝ, Continuous f → ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ p, |Walk.walk μ t n f p - action μ K f t p| < ε) ∧
    Walk.Limit μ K ∧ Canonical K :=
  ⟨fun _ hf _ => k.walk_generator h hf,fun _ hf _ ht _ => k.walk_uniform h hf ht,
    k.walk_recovery h⟩

end MetricConventions

section Energy
open Harmonic Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric V X) (h : Riemann.HeatKernel V μ K)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) {m : ℕ} (c : Ordered.Coordinates m W)

/-- Individual walls in §3. The distance is to the entire affine family.
The vector summands add up to the negative log-density Hessian applied
to the gradient. No cancellation between distinct roots is required. -/
theorem wall_terms {n : J → ℕ} (p : CentralForm Q Λ) (hn : Natural Q n)
    {f : W → ℝ} (hf : SmoothFlat Q Λ f) {S : Set W} (hc : IsCompact S) :
    (∀ x, PDE.Free Q x → ∀ v, second (Real.log ∘ jac Q n) x v (Stratum.gradV f x) =
      -⟪v,∑ i, Chamber.rootTerm (Q i) f x⟫) ∧
    ∀ i, IntegrableOn (fun x => jac Q n x • Chamber.rootTerm (Q i) f x) S ∧
      ∃ C > 0, ∀ x ∈ S, |D (Q i).a f x| ≤ C * Chamber.separation (Q i) x ∧
        (¬(Q i).Singular x → ‖Chamber.rootTerm (Q i) f x‖ ≤ C / Chamber.separation (Q i) x) ∧
        jac Q n x * ‖Chamber.rootTerm (Q i) f x‖ ≤ C :=
  ⟨fun _ hx => Chamber.root_sum hn hx _,fun i =>
    ⟨Chamber.root_integrable hn p hf hc i,Chamber.individual hn p hf hc i⟩⟩

include s h

/-- The energy is the integral of half the squared norm of the componentwise
positive part of the gradient. Its derivative is the reaction integral minus
the Dirichlet integral. Both are finite, with the indicated signs. -/
theorem energy_identity (p : PanelTests c.axes Λ Q) (a : ℝ → ℝ) (ha : Continuous a) :
    let G := fun t => Riemann.action μ K (Riemann.radialAt (q.expo 0) a) t ∘
      (q.expo ∘ q.J.axis)
    let n := fun i => Module.finrank ℝ (q.J.root i)
    (∀ t, 0 < t →
      IntegrableOn (fun x => jac Q n x * Chamber.dissipation c (G t) x) (Chamber.cell c) ∧
      IntegrableOn (fun x => jac Q n x * Chamber.reaction c Q n (G t) x) (Chamber.cell c) ∧
      0 ≤ Chamber.loss c Q n (G t) ∧ Chamber.interactionTerm c Q n (G t) ≤ 0 ∧
      HasDerivAt (fun s => Chamber.energy c Q n (G s))
        (-Chamber.loss c Q n (G t) + Chamber.interactionTerm c Q n (G t)) t) ∧
    AntitoneOn (fun t => Chamber.energy c Q n (G t)) (Set.Ioi (0:ℝ)) :=
  q.radial_energy s h c p ha

theorem pole_energy (hc : Ordered.Conditions c Λ (jac Q (fun i => Module.finrank ℝ (q.J.root i)))
    (fun t x => K t (q.expo 0) (q.expo (q.J.axis x)))) :
    let n := fun i => Module.finrank ℝ (q.J.root i)
    let G := fun t x => K t (q.expo 0) (q.expo (q.J.axis x))
    (∀ t, 0 < t → Chamber.Law c Q n G t) ∧
    AntitoneOn (fun t => Chamber.energy c Q n (G t)) (Set.Ioi (0:ℝ)) :=
  q.energy s h c hc

end Energy

section PositiveParts
open Harmonic Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric V X) (h : Riemann.HeatKernel V μ K)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) {m : ℕ} (c : Ordered.Coordinates m W)

include s h

/-- Smooth decreasing data have coordinate inequalities on the closed
simplex. The proof uses the energy identity through time zero. -/
theorem decreasing_data (p : PanelTests c.axes Λ Q) (a : ℝ → ℝ)
    (ha : Continuous a) (hm : AntitoneOn a (Set.Ici 0))
    (hf : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,ℝ) ∞ (Riemann.radialAt (q.expo 0) a)) :
    Ordered.Compared c.axes (fun t => Riemann.action μ K (Riemann.radialAt (q.expo 0) a) t ∘
      (q.expo ∘ q.J.axis)) :=
  q.bump_order s h c p ha hm hf

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
/-- Value and first derivative of the positive-time evolution of the
normalized point-source approximants, in any smooth parametrization. -/
theorem point_limit (x : X) {φ : W → X} (hφ : ContMDiff 𝓘(ℝ,W) 𝓘(ℝ,V) ∞ φ)
    {t : ℝ} (ht : 0 < t) (z v : W) :
    let U := fun r => Riemann.action μ K (Riemann.Seed.data μ x r) t ∘ φ
    Tendsto (fun r => U r z) (𝓝[>] 0) (𝓝 (K t x (φ z))) ∧
    Tendsto (fun r => fderiv ℝ (U r) z v) (𝓝[>] 0) (𝓝 (fderiv ℝ (K t x ∘ φ) z v)) :=
  s.seed_limit h x hφ ht z v

omit [MeasurableSpace W] [BorelSpace W] in
/-- A second derivation of the positive cases via the integrated
positive gradient, smooth point-source approximations and radial folding. -/
theorem by_energy (p : PositiveForm Q Λ) :
    ∃ (r : ℕ) (b : Ordered.Coordinates r W), (∀ x, b.simplex x → InCell Λ x) ∧
      Ordered.Compared b.axes (fun t x => K t (q.expo 0) (q.expo (q.J.axis x))) ∧
      ∀ t, 0 < t → StrictlyDecreases (K t) :=
  q.positive_energy s h p

end PositiveParts

section LengthSystems
open Enlarged
open scoped RealInnerProductSpace
variable {r : ℝ} {u v : V} {b : Fin 4 → V}

omit [FiniteDimensional ℝ V] in
/-- Each of the triples in the G₂ display gives A₂. The long triple
generates the given lattice by coroots. The short triple has this
lattice as its full coweight lattice, with index three over its coroots. -/
theorem hex_forms (h : HexFrame r u v) (hs : space ![u,v] = ⊤) :
    let A := rescale r u
    let B := rescale (3*r) v
    triangle A ((3:ℝ) • B) (4/r) ∧ periods A ((3:ℝ) • B) = hex u v ∧
    (∀ L, coweightTest L A ((3:ℝ) • B) ↔ L ≤ hex (thirdAxis v) u) ∧
    triangle B A (4/(3*r)) ∧ periods B A = hex v ((3:ℝ) • u) ∧
    (∀ L, coweightTest L B A ↔ L ≤ hex u v) ∧
    periods B A ≤ hex u v ∧
    Nat.card (hex u v ⧸ (periods B A).comap (hex u v).subtype) = 3 := by
  obtain ⟨ha,hb,hc,-⟩ := hex_long h hs
  exact ⟨ha,hb,hc,hex_short h hs⟩

open ClassicalType in
omit [FiniteDimensional ℝ V] in
theorem four_forms (h : Chart r b) (L : Submodule ℤ V) :
    let a := rescale r ∘ b
    (shortTest a (fun x => corootOf x ∈ L) ↔ even b ≤ L) ∧
    (shortTest a (integerOn L) ↔ L ≤ half b) ∧
    (longTest a (fun x => corootOf x ∈ L) ↔ half b ≤ L) ∧
    (longTest a (integerOn L) ↔ L ≤ half (halfBlocks b)) :=
  ⟨four_short_lower h,four_short_upper h,four_long h⟩

omit [FiniteDimensional ℝ V] in
theorem four_ordered (h : ClassicalType.Chart 1 b) :
    ∃ c : Harmonic.Ordered.Coordinates 3 V, c.axes = ordered b ∧
      (∀ i, c.length i = 1/(2*sizes i)) ∧
      ∀ x, let a := fun i => ⟪b i,x⟫
           (∀ i, ⟪c.axis i,x⟫ = turn (a 0) (a 1) (a 2) (a 3) i) ∧
           (c.simplex x ↔ Enlarged.alcove (a 0) (a 1) (a 2) (a 3)) :=
  four_coordinates h

end LengthSystems

section Fold
open Harmonic Bundle Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Riemann.Symmetric V X) (h : Riemann.HeatKernel V μ K)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {J : Type} [Fintype J] {Q : J → Factor W} {Λ : Submodule ℤ W}
    (q : Riemann.Restricted V X Q Λ) {m : ℕ} (c : Ordered.Coordinates m W)

open Enlarged
include s h

/-- The finite orthogonal group on the flat preserves the pole kernel
and the heat action on distance profiles. The same element folds
the entire minimizing radius into the ordered simplex. -/
theorem enlarged (p : PanelTests c.axes Λ Q) :
    let G := symmetries Q Λ (fun i => Module.finrank ℝ (q.J.root i))
    Finite G ∧ group Q ≤ G ∧ reflections c.axes ≤ G ∧
    (∀ x, InCell Λ x ↔ ∃ T ∈ reflections c.axes,
      ∀ t ∈ Set.Icc (0:ℝ) 1, T (t • x) ∈ region (panels c.axes)) ∧
    ∀ T ∈ G, (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis (T v))) =
      K t (q.expo 0) (q.expo (q.J.axis v))) ∧
    (∀ a : ℝ → ℝ, Continuous a → ∀ t, 0 ≤ t → ∀ v,
      Riemann.action μ K (Riemann.radialAt (q.expo 0) a) t (q.expo (q.J.axis (T v))) =
      Riemann.action μ K (Riemann.radialAt (q.expo 0) a) t (q.expo (q.J.axis v))) :=
  q.enlargement s h p

end Fold

section Turns
open Harmonic Four Enlarged ClassicalType Real
open scoped RealInnerProductSpace
variable {r : ℝ} {a : Fin 2 → V} {b e : Fin 4 → V} {L : Submodule ℤ V}

omit [FiniteDimensional ℝ V] in
/-- The rotation and the two length scales in B₂ = C₂, with both root orbits. -/
theorem eighth_turn (h : Chart r a) :
    (∀ i, Enlarged.diagonal a i = √2 • rotate a (π/4) i ∧
      halfDiagonal a i = (√2/2) • rotate a (π/4) i) ∧
    (even a = cube (Enlarged.diagonal a) ∧ half a = cube (halfDiagonal a)) ∧
    (Chart (2*r) (Enlarged.diagonal a) ∧ Chart (r/2) (halfDiagonal a)) ∧
    ∀ g : V → ℝ, Function.Even g →
    let b := rescale r ∘ a
    let c := rescale (2*r) ∘ Enlarged.diagonal a
    let d := rescale (r/2) ∘ halfDiagonal a
    g (b 0) + g (b 1) = pair g (c 0) (c 1) ∧
    pair g (b 0) (b 1) = g ((2:ℝ) • c 0) + g ((2:ℝ) • c 1) ∧
    g ((2:ℝ) • b 0) + g ((2:ℝ) • b 1) = pair g (d 0) (d 1) ∧
    pair g (b 0) (b 1) = g (d 0) + g (d 1) :=
  ⟨diagonal_scales a,two_cubes a,two_charts h,oriented_roots a r⟩

omit [FiniteDimensional ℝ V] in
/-- The three half-sign columns give orthonormal coordinates on the sum-zero
plane. Their integer image is exactly the degree-two extension. -/
theorem half_signs (h : TypeA.Frame r b) (lo : TypeA.coroots b ≤ L)
    (hi : L ≤ TypeA.weights b) (hd : TypeA.index b L = 2) :
    Set.range tetraIsometry = {y | ∑ i, y i = 0} ∧
    (∀ x, tetraIsometry (tripleCoords r b x) = fourCoords r b x) ∧
    fourCoords r b '' (L : Set V) = tetraIsometry '' integralGrid 3 ∧
    L = cube (TypeA.axes b) ∧
    ∀ g : V → ℝ, Function.Even g →
      ∑ i, ∑ j, (if i = j then 0 else g (TypeA.root r b i j)) =
        ∑ i, ∑ j, if i = j then 0 else
          pair g (rescale r (TypeA.axes b i)) (rescale r (TypeA.axes b j)) :=
  ⟨range_tetra,tetra_coordinates h,tetra_lattice h lo hi hd,(degree_two h lo hi).mp hd,
    fun _ => TypeA.axis_mass h⟩

omit [FiniteDimensional ℝ V] in
/-- D₄ triality exchanges the three intermediate lattices by elements of
the enlarged group preserving the extra short orbit as well. -/
theorem triality (h : Chart r e) :
    let T := reflect (halfSum e)
    let U := reflect (e 0)
    let d := rescale r ∘ e
    let F := Four.short (d 0) (d 1) (d 2) (d 3)
    (∀ g : V → ℝ, Function.Even g → F (g ∘ T) = F g ∧ F (g ∘ U) = F g) ∧
    (∀ x, x ∈ even e ↔ T x ∈ even e) ∧ (∀ x, x ∈ even e ↔ U x ∈ even e) ∧
    (∀ x, x ∈ cube e ↔ T x ∈ companion e) ∧
    (∀ x, x ∈ extension e ↔ U x ∈ companion e) :=
  Enlarged.triality h

end Turns

section DeckAction

open Bundle Manifold Riemann
open scoped Manifold

/-- The CAT(0) center argument in §8. A translation of positive constant
displacement produces a genuine metric product with a real line. -/
theorem clifford {A : Type} [MetricSpace A] (h : Hadamard.Comparison A)
    (f : A ≃ᵢ A) {D : ℝ} (hd : 0 < D) (e : ∀ x, dist x (f x) = D) (o : A) :
    ∃ (Y : Type) (_ : MetricSpace Y) (u : A ≃ ℝ × Y),
      (∀ x y, dist x y^2 = dist (u x).1 (u y).1 ^ 2 + dist (u x).2 (u y).2 ^ 2) ∧
      ∀ x, u (f x) = ((u x).1 + D, (u x).2) := by
  obtain ⟨u,a,b⟩ := (show Hadamard.Shift f D from ⟨hd,e⟩).splitting h o
  exact ⟨_,inferInstance,u,a,b⟩

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]

/-- For any intrinsic universal product over the given compact symmetric
space, symmetries descend and deck maps act separately. No nontrivial
CAT(0) factor without a Euclidean line factor can occur. -/
theorem deck_actions (s : Symmetric V X)
    {ι : Type} [Fintype ι] {B : ι → Type} [∀ i, MetricSpace (B i)]
    {T : ∀ i, B i → B i ≃ᵢ B i} [SimplyConnectedSpace (PiLp 2 B)]
    {p : PiLp 2 B → X} (h : ∀ i, PointReflections (T i))
    (j : ∀ i, PolarHeat.Joined (B i)) (c : LocalCover p) :
    let U := PointReflections.product T
    IsConnected (PointReflections.transformations U) ∧
    IsDiscrete {g : PiLp 2 B → PiLp 2 B | Continuous g ∧ ∀ x, p (g x) = p x} ∧
    (∃ u : Symmetries X, ∀ a b, p (U a b) = u.flip (p a) (p b)) ∧
    (∀ i, ∀ x y : B i, ∃ e ∈ transvections U, (∀ z, z i = x → e z i = y) ∧
      ∀ k, k ≠ i → ∀ z, e z k = z k) ∧
    (∀ g : PiLp 2 B → PiLp 2 B, Continuous g → (∀ x, p (g x) = p x) →
      Isometry g ∧ Function.Surjective g ∧
      (∀ w ∈ transvections U, ∀ x, w (g x) = g (w x)) ∧
      ∀ i, ∃ u : B i ≃ᵢ B i, (∀ x, g x i = u (x i)) ∧
        ∀ w ∈ transvections (T i), ∀ z, w (u z) = u (w z)) ∧
    ∀ i, Hadamard.Comparison (B i) → Subsingleton (B i) ∨ Hadamard.HasLineFactor (B i) :=
  s.deck_actions h j c

end DeckAction

section RootRotations

open Bundle Manifold Riemann Real MeasureTheory
open scoped Manifold RealInnerProductSpace
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι : Type} [Fintype ι] {Q : ι → Factor W} {L : Submodule ℤ W}
    (q : Restricted V X Q L) (s : Symmetric V X) {i : ι} {v : W}
include s

/-- A joint smooth one-parameter group in the connected isotropy for each
root direction. RotationField gives both manifold derivatives and their
signs. The same group acts along every ray in the marked flat. -/
theorem root_rotations :
    ∃ σ : X → X ≃ᵢ X, (∀ x, AtPoint V x (σ x)) ∧
      ∃ e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,V) (q.expo 0),
        (∀ u, mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,V) q.expo 0 u = e u) ∧
        ∀ i, ∀ z ∈ q.J.root i, ∃ g, q.RootFlow e σ i z g ∧
          (∀ x, sin (π*⟪(Q i).a,x⟫) = 0 → ∀ t, g t (q.expo (q.J.axis x)) = q.expo (q.J.axis x)) ∧
          (∀ x r, ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,V) (fun t => g t (q.expo (r • q.J.axis x))) 0 1‖ =
            |sin (r*(π*⟪(Q i).a,x⟫))| * ‖z‖) ∧
          (‖z‖ = 1 → ∀ x, |⟪(Q i).a,x⟫| = 1 → InCell L x →
            (Set.range (fun t => g t (q.expo ((1/2:ℝ) • q.J.axis x)))).Infinite ∧
            ∀ t, let c := fun r : ℝ => g t (q.expo (r • q.J.axis x))
                 c 0 = q.expo 0 ∧ c 1 = q.expo (q.J.axis x) ∧
                 Geodesic ‖x‖ c ∧ Segment c) := by
  obtain ⟨σ,hσ,e,he,h⟩ := q.flows s
  refine ⟨σ,hσ,e,he,fun j z hz => ?_⟩
  obtain ⟨g,hg⟩ := h j z hz
  exact ⟨g,hg,hg.wall q s e,hg.speed q s e,fun hu x hx hm =>
    ⟨(hg.midpoints q s e hu x hx).2.2,hg.minimizers q s e hu x hx hm⟩⟩

/-- On a minimizing remote root wall the distinct arcs force divergence
after removal of the ordinary Gaussian scale. -/
theorem wall_multiplicity [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel V μ K) (hv : |⟪(Q i).a,v⟫| = 1)
    (hm : InCell L v) :
    (routes (q.expo 0) (q.expo (q.J.axis v))).Infinite ∧
    Tendsto (fun t : ℝ => t^((Module.finrank ℝ V:ℝ)/2) *
      exp (‖v‖^2/(4*t)) * K t (q.expo 0) (q.expo (q.J.axis v))) (𝓝[>] 0) atTop :=
  ⟨q.routes_on_wall s hv hm,q.wall_diverges s k hv hm⟩

end RootRotations

section RoundAddition

open Round.Harmonics Module
open scoped RealInnerProductSpace

variable [Nontrivial V]

/-- Full spaces of homogeneous harmonic restrictions, with the ordinary Euclidean Laplacian. -/
theorem spherical_harmonics (f : C(S V,ℝ)) :
    (f ∈ oneSpace V ↔ Restriction 1 f) ∧ (f ∈ twoSpace V ↔ Restriction 2 f) ∧
    (f ∈ twoSpace V ↔ Represents f) := ⟨linear_iff,quadratic_iff,trace_iff⟩

variable [MeasurableSpace V] [BorelSpace V]

/-- Section 10 on a sphere of dimension m, with normalized spherical measure. -/
theorem addition_formula {m : ℕ} (hd : finrank ℝ V = m+1) (hm : 2 ≤ m) :
    Reproduces (oneSpace V) first ∧ Reproduces (twoSpace V) second ∧
    (finrank ℝ (oneSpace V) : ℝ) = (m : ℝ)+1 ∧
    (finrank ℝ (twoSpace V) : ℝ) = (m : ℝ)*(m+3)/2 ∧
    ∀ x y : S V, first x y = ((m : ℝ)+1)*⟪x.val,y.val⟫ ∧
      second x y = ((m : ℝ)*(m+3)/2) * ((((m : ℝ)+1)*⟪x.val,y.val⟫^2-1)/m) :=
  addition hd hm

end RoundAddition

section GivenSource

open Bundle Manifold Riemann MeasureTheory
open scoped Manifold

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Symmetric V X) (k : HeatKernel V μ K) (o : X)
include s k

/-- Theorems 1.1 and 12.1 with a fixed source. The same time set controls every ray. -/
theorem given_source :
    let B := {t | 0 < t ∧ ∀ γ : ℝ → X, γ 0 = o → Segment γ →
      AntitoneOn (fun u => K t o (γ u)) (Set.Icc (0:ℝ) 1)}
    List.TFAE [∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, t n ∈ B,
      ∀ t : ℝ, 0 < t → ∀ γ : ℝ → X, γ 0 = o → Segment γ → 0 < dist o (γ 1) →
        StrictAntiOn (fun u => K t o (γ u)) (Set.Icc (0:ℝ) 1),
      Listed X, ∃ t : ℕ → ℝ, Function.Injective t ∧ ∀ n, t n ∈ B] ∧
    (¬Listed X → B.Finite) ∧
    ∀ t : ℝ, 0 < t → t ∉ B → ∃ γ : ℝ → X, γ 0 = o ∧
      Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
      ∃ l r : ℝ, 0 < l ∧ l < r ∧ r < 1 ∧ ∀ u ∈ Set.Ioo l r,
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t o (γ a)) d u :=
  ⟨(s.global_at k o).1,(s.global_at k o).2,fun _ ht hn => s.bad_at k ht hn⟩

/-- The geodesic is fixed before choosing a large time. Its open rise interval may vary. -/
theorem given_rise (h : ¬Listed X) (i : Irreducible X) :
    ∃ γ : ℝ → X, γ 0 = o ∧ Geodesic (dist o (γ 1)) γ ∧ Segment γ ∧ 0 < dist o (γ 1) ∧
      ∃ T > (0:ℝ), ∀ t ≥ T, ∀ᶠ u in 𝓝 (1:ℝ),
        ∃ d : ℝ, 0 < d ∧ HasDerivAt (fun a => K t o (γ a)) d u :=
  (s.irreducible_at k o i h).2

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {L : Submodule ℤ W} {ι : Type} [Fintype ι] {Q : ι → Factor W}

theorem given_torus [DiscreteTopology L] [IsZLattice ℝ L] (e : X ≃ᵢ Flat L) :
    PoleClaim K o (FlatList L) ∧ (¬FlatList L → LateRiseAt K o) :=
  s.torus_at k o e

theorem given_table (q : Restricted V X Q L) (c : Cartan Q) :
    PoleClaim K o (c.Listed L) ∧ (¬c.Listed L → LateRiseAt K o) :=
  q.pole s k o c

end GivenSource

section PositiveRoots

open Bundle Manifold Riemann Real MeasureTheory Module
open scoped Manifold ContDiff RealInnerProductSpace
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) {γ : ι → V} {a d : V}
include q s k

/-- Lemma 11.1 with the positive roots of the specified chamber and ordinary logarithmic Hessian. -/
theorem positive_face (hs : SimplyConnectedSpace X)
    (ho : ∀ i, γ i = (Q i).a ∨ γ i = -(Q i).a) (h : ∀ i, ⟪γ i,a⟫ ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ i, ⟪γ i,a⟫ = 0 ∨ ⟪γ i,a⟫ = 1 → ⟪γ i,d⟫ = 0) :
    let G := fun t (y : V) => K t (q.expo 0) (q.expo (q.J.axis y))
    let S₁ := Finset.univ.filter (fun i => ⟪γ i,a⟫ = 1)
    let M₁ := ∑ i ∈ S₁, (Q i).m
    let g := fun x => log (Stratum.Chamber.F Q γ a x)
    ∃ (c C δ τ ℓ : ℝ) (b : ℝ → ℝ) (H : ℝ → ℝ → ℝ), 0 < c ∧ 0 < C ∧ 0 < δ ∧ 0 < τ ∧
      (∀ u : ℝ, |u| < δ → ContDiffAt ℝ ∞ b u ∧ ∀ t ∈ Set.Ioo (0:ℝ) τ,
        G t (a+u • d) = c * t^(-((finrank ℝ E : ℝ) + M₁)/2) * exp (-‖a+u • d‖^2/(4*t)) *
          Stratum.Chamber.A Q γ a (a+u • d) * (1 + t*b u + H t u) ∧
        ContDiffAt ℝ 1 (H t) u ∧ |H t u| ≤ C*t^2 ∧ |deriv (H t) u| ≤ C*t^2) ∧
      (∀ᶠ ε in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (fun u : ℝ => correction Q G
        ((1-ε) • (a+u • d))) 0) ∧
      Tendsto (fun ε : ℝ => deriv (fun u : ℝ => correction Q G ((1-ε) • (a+u • d))) 0)
        (𝓝[>] 0) (𝓝 ℓ) ∧
      deriv b 0 = ℓ - ∑ i ∈ S₁, (Q i).m * fderiv ℝ (fderiv ℝ g) a (γ i) d :=
  q.positive_expansion s k hs ho h ht

end PositiveRoots

section GrassmannExistence

open Riemann ThreePlane ThreePlane.Flat ClassicalType Real Stratum
open scoped Matrix.Norms.Frobenius
attribute [local instance] RotationGroup.euclidean

/-- The oriented real three-plane Grassmannians in dimension s+6, s positive. -/
theorem oriented_spaces {s : ℕ} (hs : 0 < s) : ∃ G, Occurs s G :=
  ThreePlane.Flat.occurs hs

/-- Transfer to any realization by orthonormal frames modulo SO(3). -/
theorem oriented_profile {s : ℕ} {G : ℝ → plane s → ℝ} (h : Occurs s G)
    [CompactSpace X] {P : Ordered s → X} (a : Framed (1/8) P)
    {K : ℝ → X → X → ℝ} (k : Canonical K) :
    (∀ t, 0 < t → ∀ x, K t (P (angles 0)) (P (angles x)) = G t x) ∧
    {t | Good K t}.Finite ∧ FixedRise K :=
  h.profile a k

theorem cancellation_example : ∃ G, Occurs 2 G ∧
    let f := axis 2
    let Q := factors 2
    let r := size
    let x := ClassicalType.point f 1 2
    let d := direction f 1 2
    (∀ y, ClassicalType.Star Q y → Riemann.correction Q G y =
      14*π^2/r + transportSum Q y) ∧
    Line Q x d ∧ ampSlope Q x d = 0 ∧ Stratum.shift Q x d = 0 ∧
    (∃ (c : ℝ) (b : ℝ → ℝ), 0 < c ∧
      Expansion (fun t s => scaledFace Q G x d t s / (c * amp Q (x+s • d))) (fun _ => 1) b ∧
      deriv b 0 = (405/4 - 27*√3/4*π - 6*π^2) / r ∧ 0 < deriv b 0) ∧
    Tendsto (fun t => (fderiv ℝ (G t) x d / G t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 ((405/4 - 27*√3/4*π - 6*π^2) / r)) :=
  ThreePlane.Flat.cancellation_example

open ClassicalType.Band Harmonic

theorem tie_example : ∃ G, Occurs 3 G ∧
    let f := axis 3
    let r := size
    ∃ (τ : Type) (D : Spectrum (plane 3) τ),
      (∀ t, 0 < t → ∀ v, G t v = D.profile t v) ∧
      D.First (Harmonic.rate (ClassicalType.minimum 2 r 1 3)) ∧
      D.layer (Harmonic.rate (ClassicalType.minimum 2 r 1 3)) =
        (84:ℝ) • Band.product (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) +
        (44:ℝ) • unitVector (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) ∧
      HasDerivAt (fun v => D.layer (Harmonic.rate (ClassicalType.minimum 2 r 1 3))
        (track f 1 2 v)) ((63-66)*Real.pi*√3/2) (1/3) :=
  ThreePlane.Flat.tie_example

end GrassmannExistence

section DerivativeTest

open Riemann Manifold Bundle MeasureTheory
open scoped ContDiff Manifold

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Symmetric E X) (k : HeatKernel E μ K)
include s k

/-- A single fixed linear combination on the manifold. This also follows
from finiteness by interpolation along any nonconstant segment. -/
theorem fixed_derivatives (hn : ¬Listed X) (o : X) :
    ∃ c : ℝ → X, c 0 = o ∧ Geodesic (dist o (c 1)) c ∧ Segment c ∧
      0 < dist o (c 1) ∧
    ∃ (I : Type) (_ : Fintype I) (w u : I → ℝ),
      (∀ i, u i ∈ Set.Ioo (0:ℝ) 1) ∧
      (∀ t, Good K t → ∑ i, w i * deriv (fun v => K t o (c v)) (u i) = 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∑ i, w i * deriv (fun v => K t o (c v)) (u i) < 0 := by
  obtain ⟨c,e,g,h,p,d⟩ := s.fixed_test_at k hn o
  subst o
  exact ⟨c,rfl,g,h,p,d⟩

end DerivativeTest

section AngularMetric
open RotationGroup NormedSpace Matrix Riemann ThreePlane ThreePlane.Flat Real Bundle Manifold MeasureTheory
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold
attribute [local instance] RotationGroup.euclidean
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

omit [FiniteDimensional ℝ V] in
theorem all_scales [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Symmetric V X) {c : ℝ} (hc : 0 < c) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace V Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,V) y)) (e : X ≃ₜ Y),
      Symmetric V Y ∧ Walk.Rescales e c :=
  Riemann.Homothety.exists_space s hc

theorem oriented_scale {s : ℕ} (hs : 0 < s) {r : ℝ} (hr : 0 < r) :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : ChartedSpace (odd s) Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)) (P : Ordered s → Y),
      Symmetric (odd s) Y ∧ SimplyConnectedSpace Y ∧ Irreducible Y ∧ Framed r P ∧
      ForHeat (odd s) Y (fun K => {t | Good K t}.Finite ∧ FixedRise K) :=
  ThreePlane.Flat.any_scale hs hr

theorem normalized_slope [CompactSpace X] {P : Ordered 2 → X} {H : ℝ → X → X → ℝ}
    (a : Framed (π^2) P) (j : Canonical H) :
    let x := ClassicalType.point (ThreePlane.Flat.axis 2) 1 2
    let d := ClassicalType.direction (ThreePlane.Flat.axis 2) 1 2
    let C := 405/4 - 27*√3/4*π - 6*π^2
    0 < C ∧ Tendsto (fun t => deriv (fun u : ℝ =>
      log (H t (P (angles 0)) (P (angles (x+u • d))))) 0 / t)
        (𝓝[>] (0:ℝ)) (𝓝 C) :=
  ThreePlane.Flat.normalized_slope a j

end AngularMetric

section JacobianRatios
open Bundle Manifold Riemann ClassicalType Triple Jacobian Real InnerProductSpace
open scoped Laplacian Manifold

theorem transport_ratios {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X) {r : ℝ} {f : Fin 3 → V}
    (hf : Chart r f) (hr : Rows Q (rescale r ∘ f) 2 0 1) :
    ∃ n, Harmonic.Natural Q n ∧ ∀ x, Inside r f x →
      let v := entry r f x
      let D := algebraic Q
      let G := geometric Q n
      amp Q x = D x / G x ∧
      radialOp Q (amp Q) x / amp Q x = Δ D x / D x - Δ G x / G x ∧
      Δ D x / D x = -longs (fun y => (1/y)^2) (v 0) (v 1) (v 2) / 2 / r ∧
      Δ G x / G x =
        (-17*π^2 - longs (fun y => (π*cot (π*y))^2) (v 0) (v 1) (v 2) / 2) / r ∧
      radialOp Q (amp Q) x / amp Q x =
        (14*π^2 - longs (fun y => Triple.g y + y*gp y) (v 0) (v 1) (v 2) / 2)/r :=
  q.transport_ratios s hf hr

end JacobianRatios

section TensorCriterion
open Bundle Manifold Riemann ProductMetric
open scoped Manifold ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι]
    {Y : ι → Type} [∀ i, MetricSpace (Y i)]
    (e : X ≃ (∀ i, Y i))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {F : ι → Type} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, ChartedSpace (F i) (Y i)]
    [∀ i, RiemannianBundle (fun y : Y i => TangentSpace 𝓘(ℝ,F i) y)]

theorem product_criterion (s : Symmetric E X) (u : ∀ i, Symmetric (F i) (Y i)) :
    (ContMDiff 𝓘(ℝ,E) (ModelWithCorners.pi fun i => 𝓘(ℝ,F i)) ∞ e ∧
     ContMDiff (ModelWithCorners.pi fun i => 𝓘(ℝ,F i)) 𝓘(ℝ,E) ∞ e.symm ∧
     ∀ (x : X) (v w : TangentSpace 𝓘(ℝ,E) x),
       ⟪v,w⟫ = ∑ i, ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun y => e y i) x v,
         mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F i) (fun y => e y i) x w⟫) ↔
    ∀ x y : X, dist x y^2 = ∑ i, dist (e x i) (e y i)^2 :=
  (show _ ↔ Splits (E:=E) (F:=F) e from
    ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.forward,h.backward,h.tensor⟩⟩).trans
    (criterion e s u)

end TensorCriterion

section SmoothList
open Bundle Manifold Riemann FlatBlocks
open scoped Manifold ContDiff RealInnerProductSpace

omit [FiniteDimensional ℝ V] in
theorem orthogonal_sum (L : Submodule ℤ V) :
    FlatList L ↔ ∃ (κ : Type) (_ : Fintype κ) (T : κ → Submodule ℤ V),
      (∀ i, Standard (T i)) ∧
      (∀ i j, i ≠ j → ∀ u ∈ T i, ∀ v ∈ T j, ⟪u,v⟫ = 0) ∧ L = ⨆ i, T i :=
  FlatBlocks.sum

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem smooth_products (s : Symmetric E X) :
    ForHeat E X (fun K => Riemann.Equivalent K (SmoothListed E X) ∧
      (¬SmoothListed E X → {t | Good K t}.Finite) ∧
      ∀ o : X, PoleClaim K o (SmoothListed E X) ∧
        (Irreducible X → ¬SmoothListed E X → LateRiseAt K o)) :=
  ProductMetric.classification s

theorem coordinate_torus (s : Symmetric E X)
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L] (e : X ≃ᵢ Flat L) :
    ForHeat E X (fun K => Riemann.Equivalent K (StandardSum L) ∧
      (¬StandardSum L → {t | Good K t}.Finite ∧ FixedRise K) ∧
      ∀ o : X, PoleClaim K o (StandardSum L) ∧ (¬StandardSum L → LateRiseAt K o)) :=
  ProductMetric.torus s e

end SmoothList

section UniversalRiemannianCover
open Bundle Manifold Riemann
open scoped Manifold ContDiff

variable [ChartedSpace V X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    (s : Riemann.Symmetric V X)
include s

/-- Section 8. The cover is a smooth, simply connected Riemannian manifold
with a product diffeomorphism identifying its tensor and global distances. -/
theorem de_rham :
    ∃ (Y : Type) (_ : MetricSpace Y) (_ : SimplyConnectedSpace Y)
      (_ : ChartedSpace V Y) (_ : IsManifold 𝓘(ℝ,V) ∞ Y)
      (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,V) y))
      (_ : IsRiemannianManifold 𝓘(ℝ,V) Y)
      (_ : IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun y : Y => TangentSpace 𝓘(ℝ,V) y))
      (p : Y → X), RiemannianCover V V p ∧ PolarHeat.Joined Y ∧ DeRham.Product V Y :=
  s.decomposition

/-- The same decomposition holds on any given universal cover. Compact type
and irreducibility can be tested on this cover, regardless of its model space. -/
theorem given_universal {Y : Type} [MetricSpace Y] [SimplyConnectedSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    {p : Y → X} (h : RiemannianCover V F p) :
    (ProperSpace Y ∧ CompleteSpace Y ∧ PolarHeat.Joined Y) ∧ DeRham.Product F Y ∧
      (CoverCriterion.CompactIrreducible V X ↔
        CompactSpace Y ∧ Nontrivial Y ∧ ¬ ProductMetric.SmoothSplit F Y) :=
  ⟨s.proper_universal h,(s.all_universal h).2,s.irreducible_cover h⟩

end UniversalRiemannianCover

section LeastLength
open Bundle Manifold Riemann
open scoped Manifold ContDiff unitInterval

variable [ChartedSpace V X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]

section
variable [IsManifold 𝓘(ℝ,V) ∞ X] [IsRiemannianManifold 𝓘(ℝ,V) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ,V) x)]

/-- The Christoffel equation in the chart at each point of the curve holds on
a neighborhood of that parameter. This test requires no symmetry or compactness. -/
theorem geodesic_equation (γ : ℝ → X) :
    (Continuous γ ∧ ∀ c, let z := chartAt V (γ c) ∘ γ
      ∀ᶠ t in 𝓝 c, HasDerivAt z (deriv z t) t ∧ HasDerivAt (deriv z)
        (-Geometry.Tensor.symbols (chartForm (γ c)) (z t) (deriv z t) (deriv z t)) t) ↔
      ∃ d, Geodesic d γ := Affine.geodesic_iff (E:=V)

/-- Smooth geodesics minimizing against every C¹ competitor. -/
theorem minimizing (γ : ℝ → X) :
    (ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,V) ∞ γ ∧
      (∀ c, Affine.equation (chartForm (γ c)) (chartAt V (γ c) ∘ γ) c) ∧
      ∀ η : ℝ → X, η 0 = γ 0 → η 1 = γ 1 → ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,V) 1 η I →
        pathELength 𝓘(ℝ,V) γ 0 1 ≤ pathELength 𝓘(ℝ,V) η 0 1) ↔
      Geodesic (dist (γ 0) (γ 1)) γ ∧ Segment γ :=
  (Affine.least_length (E:=V)).trans Affine.shortest

theorem least_torus {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {L : Submodule ℤ F} [DiscreteTopology L] [IsZLattice ℝ L]
    (e : X ≃ᵢ Flat L) (o : X) :
    ForSource V o (fun u => Affine.Classification V o u (FlatBlocks.StandardSum L) ∧
      (¬FlatBlocks.StandardSum L → Affine.Fixed V o u)) :=
  Affine.torus_order e o
end

variable (s : Riemann.Symmetric V X)
include s

theorem least_classification (o : X) :
    ForSource V o (fun u => Affine.Classification V o u (ProductMetric.ProductList V X) ∧
      (CoverCriterion.CompactIrreducible V X → ¬ProductMetric.ProductList V X →
        Affine.Fixed V o u)) := Affine.global_order s o

theorem least_irreducible (i : CoverCriterion.CompactIrreducible V X) (o : X) :
    HasCoordinates V X ∧
    ForSource V o (fun u =>
      ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
        {ι : Type} [Fintype ι] {Q : ι → Factor F} {L : Submodule ℤ F},
        Restricted V X Q L → ∀ c : Cartan Q, Affine.Classification V o u (c.Listed L) ∧
          (¬c.Listed L → Affine.Fixed V o u)) :=
  Affine.table_order s i o

end LeastLength

section CompactManifold
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff

variable [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [IsRiemannianManifold 𝓘(ℝ,V) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : X => TangentSpace 𝓘(ℝ,V) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : Riemann.HeatKernel V μ K)

include k

/-- Section 2. The test jets may have different points, directions and orders at
both endpoints. The two zero-set hypotheses are accumulation at infinity and
accumulation at a positive time. The manifold need not be symmetric. -/
theorem rigidity {J : Type} [Fintype J] (c : J → ℝ) (p q : J → Riemann.TestJet V X) :
    let f := fun t => ∑ i, c i * (p i).mixed (q i) (K t)
    AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
    (((∃ᶠ t in atTop, f t = 0) ∨ ∃ b : ℝ, 0 < b ∧ ∃ᶠ t in 𝓝[≠] b, f t = 0) →
      ∀ t, 0 < t → f t = 0) ∧
    ((¬ ∀ t, 0 < t → f t = 0) → (∀ᶠ t in atTop, f t < 0) ∨ ∀ᶠ t in atTop, 0 < f t) :=
  k.compact_rigidity c p q

/-- Section 9. Only a derivative along the specified curve is required. -/
theorem cut_derivative (a : X) (c : ℝ → X) (B : ℝ)
    (hc : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,V) c 0)
    (hb : HasDerivAt (fun u => dist a (c u)^2/2) B 0) :
    Tendsto (fun t : ℝ => 2*t*deriv (fun u => Real.log (K t a (c u))) 0)
      (𝓝[>] 0) (𝓝 (-B)) :=
  k.logarithmic_limit hc hb

/-- Distinct paths are counted by their restrictions to the closed unit interval. -/
theorem cut_many (a y : X)
    (hm : {f : Set.Icc (0:ℝ) 1 → X | ∃ γ : ℝ → X,
      Segment γ ∧ γ 0 = a ∧ γ 1 = y ∧ f = fun t : Set.Icc (0:ℝ) 1 => γ t}.Infinite) :
    Tendsto (fun t : ℝ => t^((Module.finrank ℝ V:ℝ)/2) *
      Real.exp (dist a y^2/(4*t)) * K t a y) (𝓝[>] 0) atTop :=
  k.many_geodesics a y hm

end CompactManifold

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {g : MetricRoots X R L} [CompactSpace X]

theorem general_conditional (h : SymmetricInputs g) :
    (∃ K, Canonical (X := X) K) ∧ ∀ K, Canonical (X := X) K →
      List.TFAE [¬BddAbove (goodTimes K), (goodTimes K).Infinite, SpaceList X, strict K] :=
  h.classify

theorem excluded_conditional {c : Cartan R} (b : BlockInputs g c) (s : PDE.Simple R)
    (nz : ∀ i, (R i).a ≠ 0) (a : RegularAnalysis X)
    (K : ℝ → X → X → ℝ) (k : Canonical K) (hn : ¬c.Listed L) :
    (goodTimes K).Finite ∧ rise K :=
  ⟨(b.failure s nz a k hn).finite,(b.failure s nz a k hn).rise⟩

#print axioms from_roots
#print axioms from_volume
#print axioms torus
#print axioms period_sheets
#print axioms torus_classical
#print axioms polar
#print axioms heat
#print axioms walk
#print axioms interior
#print axioms stratum
#print axioms coroot
#print axioms separation
#print axioms product
#print axioms universal
#print axioms blocks
#print axioms irreducible
#print axioms reduction
#print axioms cartan
#print axioms positive
#print axioms restricted
#print axioms general_conditional
#print axioms excluded_conditional
#print axioms manifold
#print axioms classical
#print axioms general
#print axioms excluded
#print axioms rigidity
#print axioms cut_derivative
#print axioms cut_many
#print axioms maximal_flats
#print axioms flat_immersion
#print axioms maximal_images
#print axioms embedded_order
#print axioms flat_converse
#print axioms from_curvature
#print axioms from_tensor
#print axioms from_lattice
#print axioms compact_kernel
#print axioms compact_tests
#print axioms from_face
#print axioms from_cancellation
#print axioms oriented_unit
#print axioms oriented_limit
#print axioms component_kernel
#print axioms component_tests
#print axioms bad_time
#print axioms ordinary_kernel
#print axioms component_log
#print axioms component_growth
#print axioms component_distant
#print axioms component_cover
#print axioms levi_civita
#print axioms heat_equation
#print axioms curvature_operator
#print axioms higher_derivatives
#print axioms distant_frame
#print axioms geodesic_equation
#print axioms minimizing
#print axioms least_classification
#print axioms least_irreducible
#print axioms least_torus
#print axioms de_rham
#print axioms given_universal
#print axioms point_classification
#print axioms point_irreducible
#print axioms point_torus
#print axioms point_equivalence
#print axioms point_uniqueness
#print axioms standard_torus
#print axioms symmetry_test
#print axioms tensor_splitting
#print axioms smooth_irreducible
#print axioms standard_classification
#print axioms standard_irreducible
#print axioms orthogonal_sum
#print axioms smooth_products
#print axioms coordinate_torus
#print axioms product_criterion
#print axioms transport_ratios
#print axioms all_scales
#print axioms oriented_scale
#print axioms normalized_slope
#print axioms fixed_derivatives
#print axioms oriented_spaces
#print axioms oriented_profile
#print axioms cancellation_example
#print axioms tie_example
#print axioms given_source
#print axioms given_rise
#print axioms given_torus
#print axioms given_table
#print axioms positive_face
#print axioms spherical_harmonics
#print axioms addition_formula
#print axioms root_rotations
#print axioms wall_multiplicity
#print axioms clifford
#print axioms deck_actions
#print axioms eighth_turn
#print axioms half_signs
#print axioms triality
#print axioms hex_forms
#print axioms four_forms
#print axioms four_ordered
#print axioms enlarged
#print axioms decreasing_data
#print axioms point_limit
#print axioms by_energy
#print axioms energy_identity
#print axioms pole_energy
#print axioms wall_terms
#print axioms scaling
#print axioms prescribed_pole
#print axioms Gaussian_normalization
#print axioms exceptional_examples
#print axioms spin_examples
#print axioms even_forms
#print axioms projective
#print axioms double_group
#print axioms oriented_grassmann
#print axioms B_choices
#print axioms central_minimum
#print axioms contact_logs
#print axioms weight_triangle
#print axioms sphere_edge_limit
#print axioms central_cut
#print axioms cyclic_row
#print axioms signed_rows
#print axioms exceptional_rows
#print axioms first_amplitude
#print axioms cancellation
#print axioms cyclic_short
#print axioms signed_short
#print axioms exceptional_short
#print axioms exceptional_rational
#print axioms whole_face
#print axioms off_coefficient
#print axioms varadhan
#print axioms face_expansion
#print axioms face_trace
#print axioms face_covariance
#print axioms sphere_component
#print axioms four_similarity
#print axioms sphere_pair
#print axioms sphere_terms
#print axioms sphere_failure
#print axioms sphere_spectrum
#print axioms sphere_graph
#print axioms coupled_cut
#print axioms singles
#print axioms cut_rate
#print axioms cut_slopes
#print axioms flat_product
#print axioms universal_product
#print axioms compact_product
#print axioms mixed_rate
#print axioms off_cut
#print axioms branch_rate
#print axioms midpoint_scalars
#print axioms midpoint_hessian
#print axioms finite_cover
#print axioms distant
#print axioms distant_chart
#print axioms torus_pull
#print axioms torus_gradient
#print axioms torus_slope
#print axioms acute_triangle
#print axioms acute_rise
#print axioms shortest_summand
#print axioms exceptional_tests
#print axioms exceptional_orbits
#print axioms exceptional_point
#print axioms grassmann_moments
#print axioms grassmann_flat
#print axioms signed_tests
#print axioms signed_tie
#print axioms signed_four
#print axioms signed_gradient
#print axioms signed_terms
#print axioms even_flat
#print axioms signed_forms
#print axioms cyclic_tests
#print axioms cyclic_terms
#print axioms cyclic_flat
#print axioms cyclic
#print axioms cyclic_modes
#print axioms orbits
#print axioms extra
#print axioms simplex
#print axioms mix_two
#print axioms mix_four
#print axioms quotients
#print axioms alcove
#print axioms restriction
#print axioms spectrum
#print axioms spectral_formula

end ClassificationStatement
