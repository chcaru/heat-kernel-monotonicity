/-
Theorems 1.1–1.3 and 12.1 in the tensor, its intrinsic distance, the unweighted root set and the classical point-source problem.
-/
import PolarHeat.IntrinsicPointHeat
import PolarHeat.GeometricAlternative

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace TensorIsometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [FiniteDimensional ℝ E] (r : Symmetries E X)
include r

open ProductMetric PDE Levi FlatBlocks

theorem root_order :
    letI := intrinsic E X
    (∀ x y : X, edist x y = riemannianEDist 𝓘(ℝ,E) x y) ∧
    (∀ (x : X) (z : TangentSpace 𝓘(ℝ,E) x),
      ∃ F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x), z ∈ F ∧ FlatAxes E x F.subtypeₗᵢ) ∧
    (CoverCriterion.CompactIrreducible E X →
      (∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
          (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x), FlatAxes E x A →
        Nonempty (Dynkin.Shape (restrictedRoots E x A)) ∧
          ∃! L : Submodule ℤ V, ∀ v, v ∈ L ↔ Endpoint E x (A v) x) ∧
      (∀ (x : X) {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] {p : Y → X},
        Function.Surjective p → IsCoveringMap p → ∀ z : X, Finite {y // p y = z} ∧
          Nat.card {y // p y = z} = Nat.card (FundamentalGroup X x))) ∧
    (letI := borel X
     ∀ (C : Connection E X) (μ : Measure X) (o : X) (u : ℝ → X → ℝ),
       IsLevi C → ProbabilityVolume E μ → PointHeat C μ o u →
       Affine.Classification E o u (RootList E X) ∧
       (∀ t, 0 < t → ¬Affine.Good E o u t → Affine.BadArc E o u t) ∧
       (CoverCriterion.CompactIrreducible E X → ¬RootList E X → Affine.Fixed E o u) ∧
       (CoverCriterion.CompactIrreducible E X →
         ∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
           (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x), FlatAxes E x A →
         ∀ L : Submodule ℤ V, (∀ v, v ∈ L ↔ Endpoint E x (A v) x) →
         ∀ k : Dynkin.Shape (restrictedRoots E x A),
           let P := k.Listed L (Nat.card (FundamentalGroup X x))
           Affine.Classification E o u P ∧ (¬P → Affine.Fixed E o u)) ∧
       (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
         {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L],
         X ≃ᵢ Flat L → Affine.Classification E o u (StandardSum L) ∧
           (¬StandardSum L → Affine.Fixed E o u))) := by
  letI := intrinsic E X
  have s := symmetric r
  refine ⟨s.intrinsic,s.through_axes,
    fun i => ⟨fun _ {_} _ _ _ h => s.shape_on_axes i h,fun x => s.sheet_count i x⟩,?_⟩
  intro C μ o u c v k
  exact ((sources o _).mp (s.all_orders o)).2 C μ u c v k

end TensorIsometry
end
end PolarHeat.Riemann
