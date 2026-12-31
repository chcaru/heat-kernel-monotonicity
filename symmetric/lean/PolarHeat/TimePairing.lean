/-
Move a time integral through a spatial test by commuting two bounded linear maps.
-/
import PolarHeat.TimeIntegralTest
import PolarHeat.IntegratedProbe

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {I : Type} [TopologicalSpace I] [CompactSpace I]

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
theorem time_pair (c : C(ℝ,I)) (a b : ℝ) {W : X → C(I,ℝ)} (hw : Continuous W)
    (g : C(X,ℝ)) :
    (∫ x, timeInt c a b (W x) * g x ∂μ) = ∫ s in a..b, ∫ x, W x (c s) * g x ∂μ := by
  let F := fun x => g x • W x
  have hi : Integrable F μ :=
    (g.continuous.smul hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := (timeInt c a b).integral_comp_comm hi
  rw [timeInt_apply] at h
  simpa only [F,map_smul,smul_eq_mul,ContinuousMap.integral_apply hi,ContinuousMap.smul_apply,
    mul_comm] using h

end
end PolarHeat.Riemann.Diffusion
