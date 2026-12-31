/-
In the chart at every point on the curve, its position and velocity satisfy the geodesic equation on a two-sided open interval.
-/
import PolarHeat.MetricSprayArc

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

def SprayAt (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] (γ : ℝ → X) (c : ℝ) :=
  ∃ f : ℝ → E × E, ∀ᶠ t in 𝓝 c, chartAt E (γ c) (γ t) = (f t).1 ∧
    HasDerivAt f (spray (chartForm (γ c)) (f t)) t

theorem spray_at (h : Geodesic d γ) (c : ℝ) : SprayAt E γ c := by
  obtain ⟨r,hr,f,hf,he⟩ := spray_arc (E:=E) h c
  refine ⟨fun t => slow (2*r)⁻¹ (f (pin c r t)),?_⟩
  filter_upwards [expand hf hr c,ball_mem_nhds c hr] with t ht hu
  have ha := he _ (Set.Ioo_subset_Icc_self (inside hr hu))
  rw [left hr] at ha
  exact ⟨ha,ht⟩

end Affine

end
end PolarHeat.Riemann
