/-
Complete metric geodesics are exactly the continuous curves solving the geodesic equation near each point.
-/
import PolarHeat.ChristoffelEquation
import PolarHeat.SprayGermGeodesic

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

def GeodesicEquation (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] (γ : ℝ → X) : Prop :=
  Continuous γ ∧ ∀ c, equation (chartForm (γ c)) (chartAt E (γ c) ∘ γ) c

theorem geodesic_iff : GeodesicEquation E γ ↔ ∃ d, Geodesic d γ := by
  constructor
  · rintro ⟨h,q⟩
    exact spray_geodesic (E:=E) h fun c => trajectory.mp (q c)
  rintro ⟨d,h⟩
  exact ⟨h.continuous,fun c => trajectory.mpr (spray_at h c)⟩

end Affine

end
end PolarHeat.Riemann
