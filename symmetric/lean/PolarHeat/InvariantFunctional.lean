/-
Normalized volume is a stationary weak solution on any compact manifold by Green's formula.
-/
import PolarHeat.WeakCompactExistence
import PolarHeat.ManifoldGreen
import PolarHeat.KernelSections

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def functional (μ : Measure X) [IsFiniteMeasure μ] (f : C(X,ℝ)) : StrongDual ℝ C(X,ℝ) :=
  (innerSL ℝ (ContinuousMap.toLp 2 μ ℝ f)).comp (ContinuousMap.toLp 2 μ ℝ)

lemma apply_integral (μ : Measure X) [IsFiniteMeasure μ] (f g : C(X,ℝ)) :
    functional μ f g = ∫ y, f y * g y ∂μ :=
  HeatKernel.integral_inner μ f g

lemma mean (g : C(X,ℝ)) : functional μ 1 g = ∫ y, g y ∂μ := by
  simp [apply_integral]

theorem stationary (v : ProbabilityVolume E μ) :
    Evolution (generator E X) (functional μ 1) (fun _ => functional μ 1) where
  initial := rfl
  bound _ := le_rfl
  weak _ := continuousOn_const
  derivative {t} _ u := by
    have h : functional μ 1 (generator E X u) = 0 := by
      have he := v.green (u:=fun _ => (1:ℝ)) (f:=u.val)
        (twice_of_smooth contMDiff_const) u.property
      rw [mean]
      change (∫ y, laplacian E u.val y ∂μ) = 0
      simpa only [one_mul,laplacian_const,mul_zero,integral_zero] using he
    rw [h]
    exact hasDerivAt_const _ _

end
end PolarHeat.Riemann.Diffusion
