/-
An arbitrary classical point-source solution propagated from a positive time.
-/
import PolarHeat.FundamentalSolution
import PolarHeat.HeatComparison

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
    {K F : ℝ → X → X → ℝ} {u : ℝ → X → ℝ} {s t : ℝ}

variable {o : X}

namespace DeltaSolution
variable (d : DeltaSolution E μ o u)
include d

omit [BorelSpace X] in
theorem shift (hs : 0 < s) : Solution E (fun r => u (s+r)) where
  continuous := by
    have hc : Continuous (fun z : ℝ × X => (s+z.1,z.2)) := by fun_prop
    exact d.continuous.comp hc.continuousOn
      (fun z hz => ⟨add_pos_of_pos_of_nonneg hs hz.1,hz.2⟩)
  twice r hr := d.twice _ (add_pos hs hr)
  equation r hr x := by
    have hh := (d.equation _ (add_pos hs hr) x).comp_of_eq r ((hasDerivAt_id' r).const_add s) rfl
    rw [mul_one] at hh
    exact hh

omit [BorelSpace X] in
theorem propagate [CompactSpace X] (k : HeatKernel E μ K) (hs : 0 < s) (ht : 0 < t) (x : X) :
    u (s+t) x = ∫ y, u s y * K t x y ∂μ := by
  have hc : Continuous (u s) := d.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨hs,Set.mem_univ x⟩)
  have h := (d.shift hs).unique (k.solves _ hc) (by simp [action]) ht.le
  exact (congrFun h x).trans (by simp [action,ht.ne',mul_comm])

end DeltaSolution

end
end PolarHeat.Riemann
