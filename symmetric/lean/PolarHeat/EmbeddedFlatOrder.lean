/-
The maximal-flat heat corollary on the actual Riemannian submanifold, with the orthogonal lattice list.
-/
import PolarHeat.EmbeddedFlatTorus
import PolarHeat.IntrinsicFlatLattice
import PolarHeat.UniqueFlatAxes

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

open Metric Set

attribute [local instance] tangentFinite

variable (s : Symmetric E X)
include s

theorem Symmetric.embedded_order [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K) (hi : InfinitelyOften K)
    (x : X)
    (F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)) (hf : FlatAxes E x F.subtypeₗᵢ) :
    ∃ (L : Submodule ℤ F) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L)
      (_ : ChartedSpace F (Flat L))
      (_ : RiemannianBundle (fun z : Flat L => TangentSpace 𝓘(ℝ,F) z))
      (g : Flat L → X), Symmetric F (Flat L) ∧ FlatBlocks.StandardSum L ∧ ForHeat F (Flat L) Strict ∧
      (∀ v : F, v ∈ L ↔ Endpoint E x v x) ∧
      (∀ v : F, Endpoint E x v (g (proj L v))) ∧ range g = axisImage E x F ∧
      Isometry g ∧ ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ g ∧
      ∀ z, ∀ u v : TangentSpace 𝓘(ℝ,F) z,
        ⟪mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) g z u,mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) g z v⟫ = ⟪u,v⟫ := by
  obtain ⟨L,hd,hl,c,b,g,hs,ha,hb,hr,hg,hc,ht⟩ := s.exponential_torus x F hf
  have ho := (s.maximal_flats k hi).2 _ (s.axis_flat x F hf).1
  obtain ⟨hL,hK⟩ := ho.lattice hs hg hr
  exact ⟨L,hd,hl,c,b,g,hs,hL,hK,ha,hb,hr,hg,hc,ht⟩

end
end PolarHeat.Riemann
