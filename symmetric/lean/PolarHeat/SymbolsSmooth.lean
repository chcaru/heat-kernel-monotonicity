/-
Smooth coefficients of the Levi-Civita connection in families of base points and velocities.
-/
import PolarHeat.ConnectionPull
import PolarHeat.SprayRegular

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E]

set_option synthInstance.maxHeartbeats 130000

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem smooth_symbols {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {p v w : H → E} {y : H}
    (hg : ContDiffAt ℝ ∞ g (p y)) (hp : Positive (g (p y)))
    (hx : ContDiffAt ℝ ∞ p y) (hv : ContDiffAt ℝ ∞ v y) (hw : ContDiffAt ℝ ∞ w y) :
    ContDiffAt ℝ ∞ (fun z => symbols g (p z) (v z) (w z)) y := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).comp y hx
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (g (p y)) :=
    hp.invertible.contDiffAt_map_inverse
  have hh := (hi.comp y (hg.comp y hx))
  have h₁ := (hd.clm_apply hv).clm_apply hw
  have h₂ := (hd.clm_apply hw).clm_apply hv
  have h₃ := (flip_smooth ((flip_smooth hd).clm_apply hv)).clm_apply hw
  exact hh.clm_apply (((h₁.add h₂).sub h₃).const_smul (1/2:ℝ))

end Tensor
end
end PolarHeat.Geometry
