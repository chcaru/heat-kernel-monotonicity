/-
A tensor evaluated on vector fields agrees throughout a chart with the coordinate evaluation.
-/
import PolarHeat.ScalarTensor

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

open Geometry Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]

open Change

variable {f : X → ℝ} {n : ℕ}
    {V : Fin n → (x : X) → TangentSpace 𝓘(ℝ,E) x}

open Function

set_option maxHeartbeats 720000 in
theorem tensor_chart (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (hz : z ∈ (chartAt E p).target)
    (V : Fin n → (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    inChart E (fun y => tensor f y (fun j => V j y)) p z =
      covariant (chartForm p) (inChart E f p) n (z,fun j => coord p (V j) z) := by
  let q := (chartAt E p).symm z
  let T := overlap E p q
  have hi : z ∈ T.source := recenter hz
  have he : push T (z,fun j => coord p (V j) z) =
      (chartAt E q q,fun j => (V j q : E)) := by
    refine Prod.ext rfl ?_
    funext j
    exact (field_transition hi (V j)).trans (at_center q (V j))
  refine (congrArg (covariant (chartForm q) (inChart E f q) n) he.symm).trans ?_
  symm
  refine covariant_push (ϕ:=T) _ ?_
  filter_upwards [T.open_source.mem_nhds hi] with w hw
  obtain ⟨ha,hb,hc⟩ := chart_pull hw
  exact ⟨ha,hb,hc,scalar_chart hf ((chartAt E q).map_source (in_overlap.mp hw).2),
    congrArg f (image_eq hw).symm⟩

end Levi
end
end PolarHeat.Riemann
