/-
Read the pullback of a chart metric directly from the distance in the target.
-/
import PolarHeat.LocalVelocity
import PolarHeat.ChartForm

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {x : X} {a : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Metric
namespace Fibre

variable {y : Y} {b : F} {p : X → Y} {q : Y → X}
variable {P : F → E}

omit [FiniteDimensional ℝ F] in
theorem metric_speed (ha : P b ∈ (chartAt E x).target)
    (hd : DifferentiableAt ℝ P b) (v : F) :
    Tendsto (fun t : ℝ => dist ((chartAt E x).symm (P b))
      ((chartAt E x).symm (P (b+t • v)))^2 / t^2) (𝓝[≠] 0)
      (𝓝 (chartForm x (P b) (fderiv ℝ P b v) (fderiv ℝ P b v))) := by
  have h₁ : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm (P b) :=
    (contMDiffOn_chart_symm (n := ∞) |>.contMDiffAt
      ((chartAt E x).open_target.mem_nhds ha)).mdifferentiableAt (by simp)
  have h₂ := mdifferentiableAt_iff_differentiableAt.mpr hd
  have h := local_velocity (h₁.comp b h₂) v
  rw [mfderiv_comp _ h₁ h₂,mfderiv_eq_fderiv,←real_inner_self_eq_norm_sq] at h
  exact h

end Fibre
end
end PolarHeat.Riemann
