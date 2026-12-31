/-
Differentiability of a scalar function follows from differentiability in the centered chart.
-/
import PolarHeat.ChartedScalarDerivative

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem der_chart {f : X → ℝ} (h : DifferentiableAt ℝ (inChart E f p) (chartAt E p p)) :
    MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p ∧
      fderiv ℝ (inChart E f p) (chartAt E p p) = mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p := by
  have he : f =ᶠ[𝓝 p] inChart E f p ∘ chartAt E p := by
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
    exact congrArg f ((chartAt E p).left_inv hq).symm
  have hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p := by
    rw [mdifferentiableAt_iff,modelWithCornersSelf_coe,Set.range_id,differentiableWithinAt_univ]
    exact ⟨(h.continuousAt.comp ((chartAt E p).continuousAt (mem_chart_source E p))).congr he.symm,h⟩
  exact ⟨hf,(scalar hf).2⟩

end Levi
end
end PolarHeat.Riemann
