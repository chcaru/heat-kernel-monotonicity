/-
The scaled heat diverges with infinitely many distinct minimizing paths, using the full probability measure for normalization.
-/
import PolarHeat.ComponentMinimizers

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Geometry Change
namespace Components

variable {Y : Type} [MetricSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
    {p : Y → X}

namespace Part
variable (h : Part E p)
include h

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}

open scoped ENNReal

variable [CompactSpace X] [CompactSpace Y] [IsRiemannianManifold 𝓘(ℝ,E) Y]
    {K : ℝ → X → X → ℝ} {L : ℝ → Y → Y → ℝ}
    (d : FundamentalSolution E μ K) (k : HeatKernel E (portion μ p) L)
include d k

open Function Set

theorem cut_limit (a b : Y) (hm : (paths E (p a) (p b)).Infinite) :
    Tendsto (fun t : ℝ => t^((Module.finrank ℝ E:ℝ)/2) *
      Real.exp ((riemannianEDist 𝓘(ℝ,E) (p a) (p b)).toReal^2/(4*t)) * K t (p a) (p b))
      (𝓝[>] 0) atTop := by
  letI : Nonempty Y := ⟨a⟩
  have hl := k.many_geodesics a b (h.distinct a b hm)
  apply (hl.atTop_mul_const (inv_pos.mpr (h.mass_pos d.1))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [h.finite,h.inside d k ht,mul_assoc,mul_comm (mass μ p)⁻¹]
  rfl

end Part

end Components
end
end PolarHeat.Riemann
