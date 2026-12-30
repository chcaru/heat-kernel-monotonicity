/-
The uniform logarithmic heat asymptotic on the entire manifold, including all cut points.
-/
import PolarHeat.VaradhanLower

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (s : Symmetric E X) (k : HeatKernel E μ K)
include s k
open Real Geometry Bridge

theorem Symmetric.varadhan :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y,
      |4*t * Real.log (K t x y) + dist x y ^ 2| < ε := by
  intro ε he
  filter_upwards [s.log_lower k he,(s.gaussian k).2 _ (half_pos he),self_mem_nhdsWithin]
    with t hl hu ht x y
  have hp : 0 < t := ht
  obtain ⟨hk,hb⟩ := hl x y
  refine abs_lt.mpr ⟨hb,?_⟩
  have ha := log_le_log hk ((le_abs_self _).trans (hu x y))
  rw [log_exp,le_div_iff₀' (by positivity : 0 < 4*t)] at ha
  linarith
end
end PolarHeat.Riemann
