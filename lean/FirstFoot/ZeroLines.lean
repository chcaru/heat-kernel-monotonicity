/-
Two straight lines bracket a simple moving zero using derivatives at one point only.
-/
import FirstFoot.ZeroSimple

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

def ray (t x v s : ℝ) := x+v*(s-t)

theorem ray_deriv (t x v : ℝ) : HasDerivAt (ray t x v) v t := by
  simpa only [mul_one] using! ((((hasDerivAt_id' t).sub_const t).const_mul v).const_add x)

theorem ray_self (t x v : ℝ) : ray t x v t = x := by simp [ray]

variable {f : ℝ → ℝ → ℝ} {t x v a u : ℝ}

theorem bracket_line (hf : f t x = 0) (ha : a ≠ 0) (hv : u+v*a = 0)
    (hd : ∀ b, HasDerivAt (fun s => f s (ray t x b s)) (u+b*a) t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[≠] t, f s (ray t x (v-δ) s) * f s (ray t x (v+δ) s) < 0 := by
  have he : (u+(v-δ)*a)*(u+(v+δ)*a) < 0 := by
    rw [show u = -(v*a) by linarith,show (-(v*a)+(v-δ)*a)*(-(v*a)+(v+δ)*a) =
      -(δ*a)^2 by ring]
    exact neg_neg_of_pos (sq_pos_of_ne_zero (mul_ne_zero hδ.ne' ha))
  have hh := (hd (v-δ)).tendsto_slope.mul (hd (v+δ)).tendsto_slope
  filter_upwards [hh.eventually (gt_mem_nhds he)] with s hs
  simp only [slope_def_field,ray_self,hf,sub_zero,div_mul_div_comm,← sq] at hs
  exact neg_of_div_neg_left hs (sq_nonneg _)

theorem close_zero (hf : Continuous (f u)) {δ : ℝ} (hδ : 0 < δ)
    (he : f u (ray t x (v-δ) u) * f u (ray t x (v+δ) u) < 0) :
    ∃ z, f u z = 0 ∧ |z-ray t x v u| ≤ δ * |u-t| := by
  have hz : (0:ℝ) ∈ Set.uIcc (f u (ray t x (v-δ) u)) (f u (ray t x (v+δ) u)) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp he with h|h
    · exact .inr ⟨h.2.le,h.1.le⟩
    exact .inl ⟨h.1.le,h.2.le⟩
  obtain ⟨z,hz',he'⟩ := intermediate_value_uIcc hf.continuousOn hz
  refine ⟨z,he',?_⟩
  rw [abs_le]
  rcases Set.mem_uIcc.mp hz' with h|h <;> unfold ray at * <;>
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (u-t)) hδ.le,
      mul_le_mul_of_nonneg_left (neg_le_abs (u-t)) hδ.le]

end ThetaRows

end
end HeatKernel.FirstFoot
