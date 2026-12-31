/-
The inverse tensor has zero first variation at a normal center.
-/
import PolarHeat.NormalOrigin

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

omit h hr [FiniteDimensional ℝ E] in
lemma ray_derivative (v : E) : HasDerivAt (fun t : ℝ => t • v) v 0 := by
  simpa using (hasDerivAt_id' (0:ℝ)).smul_const v

omit h hr [FiniteDimensional ℝ E] in
lemma along_ray {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : DifferentiableAt ℝ f 0) (v : E) :
    HasDerivAt (fun t : ℝ => f (t • v)) (fderiv ℝ f 0 v) 0 := by
  have ha : DifferentiableAt ℝ f ((fun t : ℝ => t • v) 0) := by simpa
  simpa only [Function.comp_def,zero_smul] using
    ha.hasFDerivAt.comp_hasDerivAt _ (ray_derivative v)

set_option maxHeartbeats 600000 in
lemma inverse_first (v : E) (L : E →L[ℝ] ℝ) :
    HasDerivAt (fun t : ℝ => (g (t • v)).inverse L) 0 0 := by
  have hi : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (g 0) :=
    (h.positive 0).invertible.contDiffAt_map_inverse
  have hd : DifferentiableAt ℝ (fun z => (g z).inverse L) (0:E) :=
    ((hi.comp 0 (h.smooth.contDiffAt.of_le (by simp))).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have he : (fun z => g z ((g z).inverse L)) = fun _ => L :=
    funext fun z => ((h.positive z).invertible.inverse_apply_eq.mp rfl).symm
  have hb := congrArg (fun f => fderiv ℝ f 0) he
  rw [fderiv_clm_apply (h.smooth.differentiable (by simp) 0)
    hd,h.first_zero hr,fderiv_fun_const] at hb
  have hc := congrArg (fun F : Form E => F v) hb
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,_root_.zero_apply,add_zero] at hc
  change g 0 _ = (0 : E →L[ℝ] ℝ) at hc
  have hz := (h.positive 0).invertible.inverse_apply_eq.mpr hc.symm
  simpa only [← hz,map_zero] using along_ray hd v

end Normalized
end
end PolarHeat.Geometry
