/-
Radial second derivatives of the phase in eigendirections of the induced metric.
-/
import PolarHeat.PrincipalTransport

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

omit [FiniteDimensional ℝ E] in
lemma gauss_first (v : E) :
    fderiv ℝ g x v v x + g x v v = ⟪v,v⟫ := by
  have hd : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hg := evaluated_deriv (h.smooth.differentiable (by simp) x) v
  have hh := (hg.comp_hasDerivAt_of_eq 0 hd (by simp)).clm_apply hd
  have he : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
    simpa using! hd.continuousAt.tendsto
  have ha := hh.unique (((innerSL ℝ v).hasFDerivAt.comp_hasDerivAt _ hd).congr_of_eventuallyEq (by
    filter_upwards [he.eventually hr] with t ht
    change g (x+t • v) v (x+t • v) = _
    rw [(h.positive (x+t • v)).symm,ht]
    exact real_inner_comm _ _))
  simpa [add_comm] using ha

lemma gauss_cov (v : E) :
    cov g heatPhase x v v = (1/2:ℝ) * g x v v + (1/4:ℝ) * fderiv ℝ g x x v v := by
  rw [cov_apply,heatPhase_grad (h.positive _) hr.self_of_nhds,heatPhase_second,
    map_smul,map_smul,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith only [h.gauss_first hr v]

lemma eigen_cov (v : E) {c : ℝ} (hl : c ≠ 0)
    (hv : g x v = c • innerSL ℝ v) :
    cov g heatPhase x v ((g x).inverse (innerSL ℝ v)) - (1/2:ℝ) * ⟪v,v⟫ =
      fderiv ℝ g x x v v / (4*c) := by
  have he : (g x).inverse (innerSL ℝ v) = c⁻¹ • v :=
    (h.positive x).invertible.inverse_apply_eq.mpr (by rw [map_smul,hv,inv_smul_smul₀ hl])
  rw [he,map_smul,h.gauss_cov hr,hv,_root_.smul_apply,innerSL_apply_apply,smul_eq_mul,
    smul_eq_mul]
  field_simp
  ring
end Normalized
end
end PolarHeat.Geometry
