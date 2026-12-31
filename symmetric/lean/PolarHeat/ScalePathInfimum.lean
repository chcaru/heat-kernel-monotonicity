/-
Scale the length of each differentiable curve, then the two infima in the intrinsic distance.
-/
import PolarHeat.IntrinsicPathMetric

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace ENNReal

namespace PolarHeat.Riemann
noncomputable section

namespace Homothety

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [g : RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {c : ℝ}

abbrev Gauge (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X] :=
  ∀ x : X, ENorm (TangentSpace 𝓘(ℝ,E) x)

def distance (n : Gauge E X) (x y : X) :=
  @riemannianEDist _ _ _ _ _ 𝓘(ℝ,E) _ _ _ n x y

omit [FiniteDimensional ℝ E] g in
theorem multiply (hc : 0 < c) (n m : Gauge E X)
    (e : ∀ (x : X) (v : TangentSpace 𝓘(ℝ,E) x),
      @enorm _ (m x) v = ENNReal.ofReal c * @enorm _ (n x) v) (x y : X) :
    distance m x y = ENNReal.ofReal c * distance n x y := by
  have h := (ENNReal.ofReal_pos.mpr hc).ne'
  unfold distance
  rw [riemannianEDist_def,riemannianEDist_def,ENNReal.mul_iInf_of_ne h ENNReal.ofReal_ne_top]
  apply iInf_congr
  intro γ
  rw [ENNReal.mul_iInf_of_ne h ENNReal.ofReal_ne_top]
  apply iInf_congr
  intro _
  rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact MeasureTheory.lintegral_congr (fun _ => e _ _)

end Homothety

end
end PolarHeat.Riemann
