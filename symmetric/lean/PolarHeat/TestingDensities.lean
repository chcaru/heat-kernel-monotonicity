/-
Twice continuously differentiable scalar tests determine a continuous density.
-/
import PolarHeat.WeakHeatDensity
import PolarHeat.OrthogonalModel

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

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)
include v

theorem density_ext {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u : domain E X, (∫ y, f y * u.val y ∂μ) = ∫ y, g y * u.val y ∂μ) : f = g := by
  haveI : Nonempty X := by
    obtain ⟨x,-⟩ := MeasureTheory.nonempty_of_measure_ne_zero (μ:=μ) (s:=Set.univ) (by simp)
    exact ⟨x⟩
  letI := v.support
  let d : C(X,ℝ) := ⟨fun x => f x - g x,hf.sub hg⟩
  have he : (functional μ d : C(X,ℝ) → ℝ) = fun _ => 0 := by
    apply Continuous.ext_on (dense_domain E X) (functional μ d).continuous continuous_const
    intro u hu
    rw [apply_integral]
    change (∫ y, (f y - g y)*u y ∂μ) = 0
    simp only [sub_mul]
    rw [integral_sub (f:=fun y => f y * u y) (g:=fun y => g y * u y) (Walk.int (hf.mul u.continuous) μ) (Walk.int (hg.mul u.continuous) μ)]
    exact sub_eq_zero.mpr (h ⟨u,hu⟩)
  have hz : (∫ y, d y * d y ∂μ) = 0 := (apply_integral μ d d).symm.trans (congrFun he d)
  have h₁ := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (d x))
    (Walk.int (d.continuous.mul d.continuous) μ)).mp hz
  have h₂ := (Continuous.ae_eq_iff_eq μ (d.continuous.mul d.continuous) continuous_const).mp h₁
  exact funext fun x => sub_eq_zero.mp (mul_self_eq_zero.mp (congrFun h₂ x))

end
end PolarHeat.Riemann.Diffusion
