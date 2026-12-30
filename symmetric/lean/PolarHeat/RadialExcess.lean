/-
Trace of the radial phase Hessian minus the Euclidean half dimension.
-/
import PolarHeat.SincTrace
import PolarHeat.MetricPairTrace

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

open Real Module

variable {t : ℝ}

namespace Normalized
variable (h : Normalized g) (hr : ∀ᶠ y in 𝓝 x, g y y = innerSL ℝ y)
include h hr

theorem trace_excess (ha : Resolves (innerSL ℝ) a)
    (hu : ∀ i, ‖a i‖ = 1) {k : ι → ℝ}
    (he : ∀ i, ∀ᶠ t : ℝ in 𝓝 1, g (t • x) (a i) = sinc (π*(t*k i))^2 • innerSL ℝ (a i)) :
    excess g x = ∑ i, -(1/2:ℝ) * fSlope (k i) * k i := by
  rw [excess,Geometry.delta,ha.cross,ha.half,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => h.sinc_cov hr _ (hu i) _ (he i)
end Normalized
end
end PolarHeat.Geometry
