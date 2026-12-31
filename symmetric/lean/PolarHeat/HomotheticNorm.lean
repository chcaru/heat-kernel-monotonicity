/-
The extended tangent norm for the rescaled smooth metric.
-/
import PolarHeat.HomotheticTensor
import PolarHeat.ScalePathInfimum

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

namespace Homothety

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [g : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {c : ℝ}

abbrev gauge (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] : Gauge E X :=
  fun _ => inferInstance

variable [IsManifold 𝓘(ℝ,E) ∞ X]
    [gs : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

abbrev stretch (hc : 0 < c) : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x) :=
  ⟨(tensor (g := g) hc).toRiemannianMetric⟩

abbrev changed (hc : 0 < c) : Gauge E X :=
  letI := stretch (g := g) hc
  gauge E X

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 600000 in
theorem scale (hc : 0 < c) (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    @enorm _ (changed hc x) v = ENNReal.ofReal c * @enorm _ (gauge E X x) v := by
  have e : @enorm _ (gauge E X x) v = ENNReal.ofReal (Real.sqrt (g.g.inner x v v)) :=
    (ofReal_norm v).symm.trans (congrArg _ (norm_eq_sqrt_real_inner v))
  rw [e,← ENNReal.ofReal_mul hc.le]
  letI := stretch (g := g) hc
  change ‖v‖ₑ = _
  rw [← ofReal_norm,norm_eq_sqrt_real_inner]
  change ENNReal.ofReal (Real.sqrt (c^2 * g.g.inner x v v)) = _
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hc.le]

end Homothety

end
end PolarHeat.Riemann
