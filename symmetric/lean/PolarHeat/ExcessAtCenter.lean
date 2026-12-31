/-
Every summand of the phase trace, and hence the excess, has zero first variation.
-/
import PolarHeat.RadialContraction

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
variable (h : Normalized g) (hr : ∀ᶠ y in 𝓝 (0:E), g y y = innerSL ℝ y)
include h hr

lemma trace_first (v w : E) :
    HasDerivAt (fun t : ℝ => cov g heatPhase (t • v) w
      ((g (t • v)).inverse (innerSL ℝ w))) 0 0 := by
  apply HasDerivAt.congr_of_eventuallyEq _ (h.radial_trace hr v w)
  have ha := (hasDerivAt_const (0:ℝ) (innerSL ℝ w)).clm_apply
    (h.inverse_first hr v (innerSL ℝ w))
  have hb := (hasDerivAt_id' (0:ℝ)).mul (h.cross_diff hr v w).hasDerivAt
  have hc : cross g v w 0 = 0 := by simp [cross,h.first_zero hr]
  simpa only [hc,_root_.zero_apply,zero_mul,mul_zero,zero_add,map_zero,sub_zero]
    using! (ha.const_mul (1/2)).sub (hb.const_mul (1/2))

lemma excess_first (v : E) : HasDerivAt (fun t : ℝ => excess g (t • v)) 0 0 := by
  let e := stdOrthonormalBasis ℝ E
  have ha := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h.trace_first hr v (e i))
  simpa only [Finset.sum_const_zero] using! ha.sub_const (halfDim E)

end Normalized
end
end PolarHeat.Geometry
