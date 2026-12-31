/-
Uniform time differentiation for classical heat evolution from twice differentiable data.
-/
import PolarHeat.HeatActionPath

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

open Real
namespace HeatKernel
include k

variable {s t ε : ℝ}

theorem path_derivative (hf : Twice E f) (ht : 0 < t) :
    HasDerivAt (k.path f) (k.path (laplacian E f) t) t := by
  let D (s : ℝ) : C(X,ℝ →L[ℝ] ℝ) :=
    ⟨fun y => k.path (laplacian E f) s y • ContinuousLinearMap.id ℝ ℝ,
      (k.path _ s).continuous.smul continuous_const⟩
  have hd : ContinuousOn D (Set.Ioi (0:ℝ)) := by
    apply ContinuousMap.continuousOn_of_continuousOn_uncurry
    have hh := (k.path_continuous hf.continuous_laplacian).mono Set.Ioi_subset_Ici_self
    have hu : ContinuousOn (fun p : ℝ × X => k.path (laplacian E f) p.1 p.2)
        (Set.Ioi 0 ×ˢ Set.univ) :=
      (hh.comp continuous_fst.continuousOn (fun _ h => h.1)).eval
        continuous_snd.continuousOn
    exact hu.smul continuousOn_const
  have hs (s : ℝ) (hp : 0 < s) (y : X) :
      HasFDerivAt (fun r => k.path f r y) (D s y) s := by
    have hx := (k.action_derivative hf hp y).hasFDerivAt
    have he : D s y = ContinuousLinearMap.toSpanSingleton ℝ (action μ K (laplacian E f) s y) := by
      apply ContinuousLinearMap.ext
      intro r
      change k.path (laplacian E f) s y * r = r * action μ K (laplacian E f) s y
      rw [k.path_eq hf.continuous_laplacian hp.le,mul_comm]
    rw [he]
    apply hx.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with r hr using congrFun (k.path_eq hf.smooth.continuous hr.le) y
  have hh := (Parameter.uniform_deriv isOpen_Ioi hd hs ht).hasDerivAt
  rwa [show Parameter.assemble (D t) 1 = k.path (laplacian E f) t by
    ext y
    change k.path (laplacian E f) t y * 1 = _
    rw [mul_one]] at hh

end HeatKernel

end
end PolarHeat.Riemann
