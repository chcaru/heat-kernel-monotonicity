/-
Metric speed equals the norm of the tangent vector at every real parameter value.
-/
import PolarHeat.MetricGeodesicSmooth
import PolarHeat.LocalVelocity
import PolarHeat.OrbitRays

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

namespace Affine
open Metric
variable {γ : ℝ → X} {d t : ℝ}

open IntervalChart
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem velocity (h : Geodesic d γ) (t : ℝ) : ‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ t 1‖ = d := by
  have hd : 0 ≤ d := by
    obtain ⟨r,hr,he⟩ := h 0
    have hh : r/2 ∈ ball (0:ℝ) r := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hi := he _ hh _ (mem_ball_self hr)
    rw [sub_zero,abs_of_pos (half_pos hr)] at hi
    exact nonneg_of_mul_nonneg_right (hi ▸ dist_nonneg) (half_pos hr)
  apply (sq_eq_sq₀ (norm_nonneg _) hd).mp
  have hg := local_velocity (((smooth (E:=E) h) t).mdifferentiableAt (by simp)) 1
  simp only [smul_eq_mul,mul_one] at hg
  exact tendsto_nhds_unique hg (h.ratio t)

end Affine

end
end PolarHeat.Riemann
