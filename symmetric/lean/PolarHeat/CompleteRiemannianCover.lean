/-
Properness, completeness and minimizing segments follow on each simply connected smooth cover.
-/
import PolarHeat.UniversalProperness
import PolarHeat.AnyCoverIrreducible

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}

open Deck

attribute [local instance] CompactModel.metric MarkedProduct.metric UniversalLeaf.metric
open CompactModel

variable (s : Symmetric E X)
include s

variable {Y : Type} [MetricSpace Y]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

variable [SimplyConnectedSpace Y] {p : Y → X} (h : RiemannianCover E F p)
include h

theorem Symmetric.proper_universal :
    ProperSpace Y ∧ CompleteSpace Y ∧ PolarHeat.Joined Y := by
  letI := s.distance
  have c := h.localCover
  obtain ⟨W,a,b,d,J,f,P,L,m,e,_⟩ := s.universal_model (F:=F) c (Classical.arbitrary Y)
  letI := m.proper
  exact ⟨proper_of_iso e,e.completeSpace,(s.all_universal h).1⟩

end
end PolarHeat.Riemann
