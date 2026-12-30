/-
The metric roots and the two period inclusions for an actual compact Riemannian symmetric manifold.
-/
import PolarHeat.IntrinsicRestricted
import PolarHeat.IntrinsicWeyl
import PolarHeat.PeriodSandwich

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

def metricRoots : MetricRoots X ((R.pair h x).roots hf) ((R.pair h x).periods hf) where
  M := (R.orbit h x).flats hf
  T := (R.orbit h x).transvection hf
  complete := (R.orbit h x).complete_chart hf
  D := R.radialMetric h x hf
  rot := (R.orbit h x).rotation hf
  weyl := (R.pair h x).weyl hf

theorem central : CentralForm ((R.pair h x).roots hf) ((R.pair h x).periods hf) :=
  (R.metricRoots h x hf).central ((R.pair h x).simple hf) ((R.pair h x).roots_ne hf)

end Reflections

end
end PolarHeat.Riemann
