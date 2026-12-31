/-
Equip a connected open subspace with the intrinsic metric determined by the pullback of the smooth tensor.
-/
import PolarHeat.ComponentMetricTensor

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

open Pullback
variable {Y : Type} [TopologicalSpace Y] [T3Space Y] [PreconnectedSpace Y]
    {p : Y → X} (h : IsLocalHomeomorph p)
omit [FiniteDimensional ℝ E] in
theorem open_part (hp : Topology.IsOpenEmbedding p) :
    letI := charts E h
    letI := tensor E h
    letI := distance E h
    Part E p := by
  letI := charts E h
  letI := manifold E h
  letI := tensor E h
  letI := smooth_tensor E h
  letI := distance E h
  refine ⟨hp,forward E h,backward E h,fun _ _ h' => h'.1,form_on_part h,smooth E h,?_⟩
  intro y
  have hy : p y ∈ (h.localInverseAt y).source := by
    have ht := (h.localInverseAt y).map_target h.self_mem_localInverseAt_target
    rwa [h.localInverseAt_symm] at ht
  refine ⟨h.localInverseAt y,hp.injective (h.apply_localInverseAt_of_mem hy),
    (inverse_smooth E h y).contMDiffAt ((h.localInverseAt y).open_source.mem_nhds hy),?_⟩
  filter_upwards [(h.localInverseAt y).open_source.mem_nhds hy] with x hx using
    h.apply_localInverseAt_of_mem hx

end Components
end
end PolarHeat.Riemann
