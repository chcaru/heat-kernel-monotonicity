/-
The two spatial derivatives and the logarithm on every geometric maximal flat.
-/
import PolarHeat.TranslationPlane
import PolarHeat.PlaneExpansion
import PolarHeat.PoleGradient
import PolarHeat.ExponentialTrial
import PolarHeat.PositiveKernel
import PolarHeat.RealizedMetricRoots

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

theorem expansion {n : ℕ} (hn : halfDim (TangentSpace 𝓘(ℝ,E) x) < n) :
    Nonempty (PlaneExpansion (onFlat (R.metricRoots h x hf).T K) n) := by
  obtain ⟨g,U,w⟩ := R.window h x
  obtain ⟨χ,hs⟩ := w.bump
  have he := w.expansion k (truncation_bump χ) hs (R.plane h x hf) (s.fundamental k).2.1 hn
  rw [R.Exp_zero h x] at he
  exact he

theorem logControl :
    Nonempty (LogControl (onFlat (R.metricRoots h x hf).T K)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max (halfDim (TangentSpace 𝓘(ℝ,E) x)) 2)
  obtain ⟨a⟩ := R.expansion h x hf s k (max_lt_iff.mp hn).1
  exact a.logarithmic (by exact_mod_cast (max_lt_iff.mp hn).2)
end Reflections

end
end PolarHeat.Riemann
