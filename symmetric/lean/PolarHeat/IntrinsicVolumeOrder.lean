/-
The four main theorems for the same geometry using the kernel density against ordinary Riemannian volume.
-/
import PolarHeat.IntrinsicRootOrder
import PolarHeat.IntrinsicOrdinary
import PolarHeat.VolumeRises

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

theorem volume_order :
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
       IsLevi C → Volume.Raw E μ → PointHeat C μ o u →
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
  obtain ⟨e,f,g,h⟩ := root_order r
  refine ⟨e,f,g,?_⟩
  letI := borel X
  letI : BorelSpace X := ⟨rfl⟩
  intro C α o u hc a d
  have hb := a.mass
  have m := a.probability
  obtain ⟨s,b,i,j,k⟩ := h C _ o _ hc m ((a.source m hc).mp d)
  refine ⟨(Affine.scale_order hb).mp s,?_,fun hi hn => (i hi hn).unscaled hb,?_,?_⟩
  · intro t ht hn
    exact (b t ht (mt (Affine.scale_good hb t).mp hn)).unscaled hb
  · intro hi x V n p A ha L hL q
    obtain ⟨hs,hf⟩ := j hi x A ha L hL q
    exact ⟨(Affine.scale_order hb).mp hs,fun hn => (hf hn).unscaled hb⟩
  intro V n p d L l z a
  obtain ⟨hs,hf⟩ := k a
  exact ⟨(Affine.scale_order hb).mp hs,fun hn => (hf hn).unscaled hb⟩

end TensorIsometry
end
end PolarHeat.Riemann
