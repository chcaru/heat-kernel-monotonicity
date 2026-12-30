/-
Differentiate the metric dual of a one-form and compare with the Hessian.
-/
import PolarHeat.VolumeVariation

open Filter Finset Real
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section
namespace Flux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → Form E} {x : E} {f u : E → ℝ}

local notation "N" => Fin (Module.finrank ℝ E)
local notation "e" => stdOrthonormalBasis ℝ E

variable (p : ∀ᶠ y in 𝓝 x, Positive (g y)) (h : ContDiffAt ℝ ∞ g x)
    (h0 : 0 < volumeFactor (g x)) (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x)

def grad (g : E → Form E) (f : E → ℝ) (x : E) := (g x).inverse (fderiv ℝ f x)

theorem pairing {G : Form E} (hp : Positive G) (L : E →L[ℝ] ℝ) : G (G.inverse L) = L :=
  (hp.invertible.inverse_apply_eq.mp rfl).symm

include p h
include hf in
theorem grad_smooth : ContDiffAt ℝ 1 (grad g f) x := by
  have hi : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (g x) :=
    p.self_of_nhds.invertible.contDiffAt_map_inverse
  exact (hi.comp x (h.of_le (by simp))).clm_apply (hf.fderiv_right (by norm_num))

omit [FiniteDimensional ℝ E] in
theorem symmetric (v a b : E) : fderiv ℝ g x v a b = fderiv ℝ g x v b a := by
  have he : (fun y => g y a b) =ᶠ[𝓝 x] (fun y => g y b a) :=
    p.mono (fun _ hy => hy.symm a b)
  have hd := h.differentiableAt (by simp)
  rw [← tensor_deriv hd,← tensor_deriv hd,he.fderiv_eq]

include hf in
theorem grad_variation (v w : E) :
    g x (fderiv ℝ (grad g f) x v) w =
      second f x v w - fderiv ℝ g x v w (grad g f x) := by
  have he : (fun y => g y (grad g f y)) =ᶠ[𝓝 x] fderiv ℝ f :=
    p.mono fun _ hy => pairing hy _
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply (h.differentiableAt (by simp))
    ((grad_smooth p h hf).differentiableAt one_ne_zero)] at hh
  rw [eq_sub_iff_add_eq,symmetric p h v w]
  exact congrArg (fun F : E →L[ℝ] E →L[ℝ] ℝ => F v w) hh
end Flux
end
end PolarHeat.Geometry
