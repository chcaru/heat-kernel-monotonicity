/-
Extend each flat derivative continuously through time zero by translating the initial data.
-/
import PolarHeat.ActionFlatDerivative

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Harmonic
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

theorem Restricted.flat_continuous (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (v : V) :
    ContinuousOn (fun z : ℝ × V =>
      fderiv ℝ (action μ K f z.1 ∘ (q.expo ∘ q.J.axis)) z.2 v)
      {z | 0 ≤ z.1} := by
  obtain ⟨g,hg,h⟩ := q.flat_derivative s k hf v
  have hφ := continuous_fst (X := ℝ) (Y := V) |>.prodMk
    ((q.smooth.continuous.comp q.J.axis.continuous).comp continuous_snd)
  refine ((k.solves g hg).continuous.comp hφ.continuousOn ?_).congr ?_
  · exact fun z hz => ⟨hz,Set.mem_univ _⟩
  · exact fun z hz => h _ hz _
end
end PolarHeat.Riemann
