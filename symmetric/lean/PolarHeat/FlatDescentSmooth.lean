/-
Local sections descend smoothness of a Euclidean parametrization to the flat torus.
-/
import PolarHeat.TorusRealization
import PolarHeat.ImmersedFlats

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

variable {L : Submodule ℤ V} [DiscreteTopology L] [ChartedSpace V (Flat L)]
    [IsManifold 𝓘(ℝ,V) ∞ (Flat L)] {g : Flat L → X}

namespace Torus.Atlas

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem descend (h : Atlas L) (hs : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ (g ∘ proj L)) :
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ g := by
  intro z
  have hc : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) ∞ (chartAt V z) z :=
    contMDiffOn_chart.contMDiffAt ((chartAt V z).open_source.mem_nhds (mem_chart_source V z))
  apply ((hs _).comp z hc).congr_of_eventuallyEq
  filter_upwards [(chartAt V z).open_source.mem_nhds (mem_chart_source V z)] with v hv
  exact congrArg g (h.section_proj (chart_mem_atlas V _) hv).symm

end Torus.Atlas

end
end PolarHeat.Riemann
