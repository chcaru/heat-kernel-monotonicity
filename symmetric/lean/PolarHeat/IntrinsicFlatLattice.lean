/-
Read the lattice list and the classical heat conclusion on the particular embedded torus.
-/
import PolarHeat.IntrinsicFlatCorollary
import PolarHeat.FlatStandardSum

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

variable {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    [FiniteDimensional ℝ V] [ChartedSpace V (Flat L)]
    [RiemannianBundle (fun z : Flat L => TangentSpace 𝓘(ℝ,V) z)]

theorem IntrinsicFlatOrder.lattice (h : IntrinsicFlatOrder S)
    (s : Symmetric V (Flat L)) {g : Flat L → X}
    (hg : Isometry g) (he : range g = S) :
    FlatBlocks.StandardSum L ∧ ForHeat V (Flat L) Strict := by
  subst S
  have hf := h.2.2 s hg.isometryEquivOnRange
  obtain ⟨μ,K,k⟩ := hf.1
  have hT := (torus_all L).2 s (IsometryEquiv.refl _)
  exact ⟨FlatBlocks.sum.mp (((hT.2 μ K k).1.out 1 2).mp (hf.2 μ K k)),hf⟩

end
end PolarHeat.Riemann
