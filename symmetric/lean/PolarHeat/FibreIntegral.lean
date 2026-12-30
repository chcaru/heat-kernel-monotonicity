/-
Exchange the finite average over the starting fibre with integration against Cauchy data.
-/
import PolarHeat.FibreDisintegration

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]


namespace Fibre

variable {Y : Type} [MetricSpace Y] {p : X → Y} [CompactSpace X]
    (c : LocalCover p) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K) {g : X → ℝ} {t : ℝ}
include k

theorem integral (ht : 0 < t) (hg : Continuous g) (y : Y) :
    (∫ x, mean c (fun u => K t u x) y * g x ∂μ) = mean c (action μ K g t) y := by
  haveI := k.volume.1
  letI := count c y
  simp only [mean,action,if_neg ht.ne',mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum]
  intro i _
  exact Walk.int ((k.row ht _).mul hg) μ

omit [BorelSpace X] in
theorem row_continuous (ht : 0 < t) (y : Y) :
    Continuous (fun x => mean c (fun u => K t u x) y) := by
  letI := count c y
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => k.row ht i.val)

end Fibre
end
end PolarHeat.Riemann
