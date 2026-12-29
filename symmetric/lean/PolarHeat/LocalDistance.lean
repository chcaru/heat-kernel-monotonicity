/-
Exact local minimization and smoothness of squared distance near the diagonal.
-/
import PolarHeat.NormalUpper
import PolarHeat.NormalLower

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


def halfSquare (x : X) (p : E × E) :=
  dist ((chartAt E x).symm p.1) ((chartAt E x).symm p.2) ^ 2 / 2

/-- In the coordinates of any smooth Riemannian metric the kinetic energy
of the local geodesic is exactly half the squared intrinsic distance. -/
theorem local_minimal (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    halfSquare x =ᶠ[𝓝 (chartAt E x x,chartAt E x x)] Geometry.cost (chartForm x) L := by
  filter_upwards [normal_lower H,normal_upper H,H.eikonal_bound] with p hl hu hc
  rw [halfSquare,le_antisymm hu hl,Real.sq_sqrt (mul_nonneg two_pos.le hc.1)]
  ring

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem halfSquare_smooth (x : X) :
    ∀ᶠ p in 𝓝 (chartAt E x x,chartAt E x x), ContDiffAt ℝ ∞ (halfSquare x) p := by
  obtain ⟨U,L,H⟩ := metric_normal (E := E) x
  filter_upwards [(local_minimal H).eventuallyEq_nhds,H.cost_smooth] with p he hs
  exact hs.congr_of_eventuallyEq he

end
end PolarHeat.Riemann
