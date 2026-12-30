/-
Trace contribution of a unit Jacobi direction, including the removable zero frequency.
-/
import PolarHeat.GaussCovariance
import PolarHeat.JacobiLog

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
variable (h : Normalized g) (hr : ∀ᶠ y in 𝓝 x, g y y = innerSL ℝ y)
include h hr

lemma sinc_cov (v : E) (hv : ‖v‖ = 1) (b : ℝ)
    (he : ∀ᶠ t : ℝ in 𝓝 1, g (t • x) v = sinc (π*(t*b))^2 • innerSL ℝ v) :
    cov g heatPhase x v ((g x).inverse (innerSL ℝ v)) - (1/2:ℝ) * ⟪v,v⟫ =
      -(1/2:ℝ) * fSlope b * b := by
  have h₀ : g x v = sinc (π*b)^2 • innerSL ℝ v := by simpa using he.self_of_nhds
  have h₁ : g x v v = sinc (π*b)^2 := by
    rw [h₀,_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_self_eq_norm_sq,hv]
    ring
  have hp := (h.positive x).pos v (norm_pos_iff.mp (by rw [hv];exact one_pos))
  have hpos := h₁ ▸ hp
  have hs : b = 0 ∨ sin (π*b) ≠ 0 := by
    by_cases hb : b = 0
    · exact .inl hb
    right
    intro h'
    rw [sinc_of_ne_zero (mul_ne_zero pi_pos.ne' hb),h',zero_div] at hpos
    norm_num at hpos
  have h₂ := evaluated_deriv (evaluated_deriv (h.smooth.differentiable (by simp) x) v).differentiableAt v
  have hd : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id' (1:ℝ)).smul_const x
  have hd' : HasDerivAt (fun t : ℝ => g (t • x) v v) (fderiv ℝ g x x v v) 1 := by
    have hh := h₂.comp_hasDerivAt_of_eq 1 hd (one_smul _ _).symm
    rw [← tensor_deriv (h.smooth.differentiable (by simp) x),h₂.fderiv]
    exact hh
  have hz := ((logFactor_deriv hs).comp_of_eq 1 ((hasDerivAt_id' (1:ℝ)).mul_const b)
    (one_mul b).symm).const_mul (-2)
  have hh := (hd'.log (by simpa using hp.ne')).unique (hz.congr_of_eventuallyEq (by
    filter_upwards [he] with t ht
    simp only [Function.comp_apply,logFactor,ht,_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,
      real_inner_self_eq_norm_sq,hv,one_pow,mul_one,log_pow]
    push_cast
    ring))
  rw [one_smul,h₁] at hh
  rw [h.eigen_cov hr v hpos.ne' h₀]
  rw [show fderiv ℝ g x x v v / (4*sinc (π*b)^2) =
      fderiv ℝ g x x v v / sinc (π*b)^2 / 4 from by ring,hh]
  ring
end Normalized
end
end PolarHeat.Geometry
