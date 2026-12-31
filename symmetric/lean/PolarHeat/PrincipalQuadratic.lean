/-
A uniform quadratic bound for the normalized principal coefficient.
-/
import PolarHeat.PrincipalAtCenter
import PolarHeat.QuadraticUniform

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

lemma principal_quadratic :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z : E in 𝓝 0, |principal g z - 1| ≤ C * ‖z‖^2 := by
  obtain ⟨a,ha,r,hr',h₁⟩ := Quadratic.near (x := (0:E)) (H := principal g)
    (Eventually.of_forall fun _ => h.principal_smooth.contDiffAt)
  obtain ⟨b,hb,s,hs,h₂⟩ := Quadratic.near (x := (0:E)) (H := -principal g)
    (Eventually.of_forall fun _ => h.principal_smooth.neg.contDiffAt)
  refine ⟨a+b,by positivity,?_⟩
  filter_upwards [ball_mem_nhds _ hr',ball_mem_nhds _ hs] with z hz hz'
  have hu := h₁ 0 (mem_ball_self hr') z hz
  have hl := h₂ 0 (mem_ball_self hs) z hz'
  simp only [Pi.neg_apply,fderiv_neg,h.principal_first hr,neg_zero,principal_origin,
    _root_.zero_apply,sub_zero,dist_zero_right] at hu hl
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg ha.le (sq_nonneg ‖z‖)],
    by nlinarith [mul_nonneg hb.le (sq_nonneg ‖z‖)]⟩

end Normalized
end
end PolarHeat.Geometry
