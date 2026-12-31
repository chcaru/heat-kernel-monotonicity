/-
Shrink the base simultaneously for the finitely many charts upstairs.
-/
import PolarHeat.CoverPatchVolume
import PolarHeat.CoverBranches

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

open Sheets

include c

theorem small [CompactSpace X] (b : Branches p y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U ⊆ b.U ∧ U ⊆ (chartAt F y).source ∧
      ∀ i, b.q i '' U ⊆ (chartAt E (b.q i y)).source := by
  haveI := finite c.2.1 y
  have hv : ∀ᶠ z in 𝓝 y, ∀ i, b.q i z ∈ (chartAt E (b.q i y)).source := by
    rw [eventually_all]
    intro i
    exact ((b.regular i).continuousAt (b.base.mem_nhds b.mem)).preimage_mem_nhds
      ((chartAt E (b.q i y)).open_source.mem_nhds (mem_chart_source E _))
  obtain ⟨V,hV,ho,hy⟩ := _root_.mem_nhds_iff.mp hv
  let N := (chartAt F y).source
  refine ⟨b.U ∩ N ∩ V,(b.base.inter (chartAt F y).open_source).inter ho,
    ⟨⟨b.mem,mem_chart_source F _⟩,hy⟩,fun _ h => h.1.1,fun _ h => h.1.2,?_⟩
  rintro i _ ⟨z,hz,rfl⟩
  exact hV hz.2 i

end RiemannianCover
end
end PolarHeat.Riemann
