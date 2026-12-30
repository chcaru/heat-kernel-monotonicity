/-
The moving-source limits for the intrinsic heat kernel on a geometric flat.
-/
import PolarHeat.ClassicalWalk
import PolarHeat.LogSpeedComparison
import PolarHeat.DiagonalBridge

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Geometry

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (s : Symmetric E X) (k : HeatKernel E μ K)
include s k

open Bridge

theorem bridge :
    BridgeInput (R.metricRoots h x hf).T μ K (diagWeight K x) := by
  let g := R.metricRoots h x hf
  haveI := k.volume.1
  obtain ⟨p⟩ := s.resolved k
  obtain ⟨a⟩ := R.logControl h x hf s k
  obtain ⟨⟨A,hA,ha⟩,_⟩ := s.gaussian k
  have ev (t : ℝ) (ht : 0 < t) : Function.Even (onFlat g.T K t) := by
    intro y
    have hh := (s.canonical k).invariant (g.T.rev 0) t ht (g.T.chart 0) (g.T.chart y)
    rw [g.T.reversed,g.T.reversed,zero_add,sub_zero,zero_sub,g.M.center _ _ g.T.mem] at hh
    exact hh
  exact p.spatial_bridge g.D (R.central h x hf) ⟨_,A,hA,ha g.T.pole⟩ (a.speed ev)
end Reflections

end
end PolarHeat.Riemann
