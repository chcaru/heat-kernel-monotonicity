/-
The constant term of the heat polynomial is stationary at the pole.
-/
import PolarHeat.ExcessAtCenter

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

lemma principal_first : fderiv ℝ (principal g) 0 = 0 := by
  ext v
  have hp := h.principal_smooth
  have ha := (along_ray ((hp.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) 0) v).clm_apply (ray_derivative v)
  have hb := ((h.excess_first hr v).const_add ((0:ℕ):ℝ)).mul
    (along_ray (hp.differentiable (by simp) 0) v)
  have he : (fun t : ℝ => transport g 0 (principal g) (t • v)) = fun _ => 0 :=
    funext fun _ => h.principal_equation _
  have hz := (ha.add hb).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (EventuallyEq.of_eq he))
  simpa only [zero_smul,map_zero,zero_add,Nat.cast_zero,excess_zero h.origin,
    zero_mul,add_zero,_root_.zero_apply] using! hz

end Normalized
end
end PolarHeat.Geometry
