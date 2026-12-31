/-
Recover differentiability in the tangent bundle from the local representation.
-/
import PolarHeat.ChartedModelField

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 460000 in
theorem descent (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) (p : X) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (coord p Y) (chartAt E p q) → FieldAt Y q := by
  have ha := eventuallyEq_mpullback_mpullbackWithin_extChartAt (I:=𝓘(ℝ,E))
    (s:=Set.univ) (x:=p) Y
  rw [nhdsWithin_univ,modelWithCornersSelf_coe,Set.range_id,mpullbackWithin_univ] at ha
  let V : (w : E) → TangentSpace 𝓘(ℝ,E) w := fun w => (coord (E:=E) p Y w : E)
  let W := mpullback 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p) V
  have he : (fun q => (⟨q,Y q⟩ : TangentBundle 𝓘(ℝ,E) X)) =ᶠ[𝓝 p]
      (fun q => (⟨q,W q⟩ : TangentBundle 𝓘(ℝ,E) X)) := by
    filter_upwards [ha] with q hq
    exact congrArg (fun v => (⟨q,v⟩ : TangentBundle 𝓘(ℝ,E) X)) hq
  filter_upwards [he.eventuallyEq_nhds,(chartAt E p).open_source.mem_nhds (mem_chart_source E p)]
    with q hq ht hd
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p) q :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds ht)
  have hi := isInvertible_mfderiv_extChartAt (I:=𝓘(ℝ,E)) (x:=p) (y:=q) (by simpa using ht)
  exact (MDifferentiableAt.mpullback_vectorField (V:=V) (model_diff hd) hs hi (by decide)).congr_of_eventuallyEq hq

end Levi
end
end PolarHeat.Riemann
