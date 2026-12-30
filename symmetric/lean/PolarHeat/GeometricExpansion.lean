/-
An all-time-order parametrix with controlled first and mixed derivatives on open nearest cells.
-/
import PolarHeat.OffExpansion
import PolarHeat.TranslationPlane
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

theorem off_expansion (a : F) (ha : InCell ((R.pair h x).periods hf) a)
    (hs : Single ((R.pair h x).periods hf) a) :
    ∃ g U, Window E (R.Exp h x) g U ∧ raySet (a : TangentSpace 𝓘(ℝ,E) x) ⊆ U ∧
      ∀ b : ℕ, halfDim (TangentSpace 𝓘(ℝ,E) x) < b →
        Nonempty (ExpansionAt a (onFlat (R.metricRoots h x hf).T K)
          (halfDim (TangentSpace 𝓘(ℝ,E) x)) (fun t (z : F) => approx g (b+3+1) t z) b) := by
  obtain ⟨g,U,w,hU⟩ := R.cell_window h x hf a ha hs
  obtain ⟨χ,c,hc,he⟩ := truncate (ray_compact _) w.domain hU (ray_zero _)
  refine ⟨g,U,w,hU,fun b hb => ?_⟩
  have hv := w.off_expansion k c hc (R.plane h x hf) s (y := a) hU he (R.unbroken h x hf a ha hs) hb
  rw [R.Exp_zero h x] at hv
  exact hv
end Reflections

end
end PolarHeat.Riemann
