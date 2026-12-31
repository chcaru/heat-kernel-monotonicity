/-
Subtracting the squared distance to the base point keeps all first differentials unchanged.
-/
import PolarHeat.IntrinsicObservations

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,F) ∞ F (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

lemma zero_observation (y : Y) :
    ContDiffAt ℝ ∞ (obs y y) (chartAt F y y) ∧
    HasFDerivAt (obs y y) (0 : F →L[ℝ] ℝ) (chartAt F y y) := by
  have h := (obs_smooth (E:=F) y).self_of_nhds
  have p : IsLocalMin (obs (E:=F) y y) (chartAt F y y) := by
    apply Eventually.of_forall
    intro z
    simp only [obs,(chartAt F y).left_inv (mem_chart_source F y),dist_self]
    nlinarith [sq_nonneg (dist ((chartAt F y).symm z) y)]
  have hf := h.differentiableAt (by simp)
  exact ⟨h,by simpa only [p.fderiv_eq_zero] using hf.hasFDerivAt⟩
end ProductMetric

end
end PolarHeat.Riemann
