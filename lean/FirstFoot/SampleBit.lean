/-
Fourier lower bounds for individual Bernoulli factors.
-/
import FirstFoot.RayProduct

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

def fall (y : ℝ) := exp (-|y|)
def cost (δ : ℝ) := 2/(1-exp (-δ))
def bitNorm (y t : ℝ) := ‖fourier (bern (exp_pos y)).mass t‖

theorem cost_pos {δ : ℝ} (hd : 0 < δ) : 0 < cost δ :=
  div_pos (by norm_num) (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hd)))

theorem soft_bound {δ r : ℝ} (hd : 0 < δ) (hr : 0 ≤ r) (hu : r ≤ exp (-δ)) :
    exp (-(cost δ * r)) ≤ (1-r)/(1+r) := by
  have hp := exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hl : 0 < 1-r := sub_pos.mpr (hu.trans_lt hp)
  have he : (1+r)/(1-r) ≤ exp (cost δ * r) := by
    refine le_trans ?_ (add_one_le_exp _)
    calc
      _ = 2*r/(1-r)+1 := by field_simp; ring
      _ ≤ 2*r/(1-exp (-δ))+1 := by
        gcongr
      _ = _ := by unfold cost; ring
  rw [exp_neg,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity),one_mul,mul_comm]
  exact (div_le_iff₀ hl).mp he

theorem bit_expr (y t : ℝ) :
    fourier (bern (exp_pos y)).mass t = (1+(exp y : ℂ)*cis t)/((1+exp y : ℝ):ℂ) := by
  apply Complex.ext <;>
    simp [cis,(transform _ _).1,(transform _ _).2,bern_cos,bern_sin,
      Complex.exp_re,Complex.exp_im,Complex.div_re,Complex.div_im,Complex.normSq_apply] <;>
    field_simp

theorem bit_lower (y t : ℝ) : |1-exp y| / (1+exp y) ≤ bitNorm y t := by
  have h := abs_norm_sub_norm_le (1:ℂ) (-((exp y:ℂ)*cis t))
  rw [bitNorm,bit_expr,norm_div,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (show 0 < 1+exp y by positivity)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simpa [cis,Complex.norm_exp,abs_of_pos (exp_pos y)] using h

theorem single_lower {δ y : ℝ} (hd : 0 < δ) (hy : δ ≤ |y|) (t : ℝ) :
    exp (-(cost δ * fall y)) ≤ bitNorm y t := by
  refine le_trans (soft_bound hd (exp_pos _).le
    (exp_le_exp.mpr (neg_le_neg hy))) (le_trans (le_of_eq ?_) (bit_lower y t))
  unfold fall
  rcases le_total y 0 with h|h
  · rw [abs_of_nonpos h,neg_neg,abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr h))]
  rw [abs_of_nonneg h,exp_neg,abs_of_nonpos (sub_nonpos.mpr (one_le_exp_iff.mpr h))]
  field_simp
  ring

theorem single_center (t : ℝ) : bitNorm 0 t = ‖1+cis t‖/2 := by
  rw [bitNorm,bit_expr,exp_zero,one_add_one_eq_two,Complex.ofReal_one,one_mul,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem flip_norm (p : IntegerLaw) (t : ℝ) :
    ‖fourier p.flip.mass t‖ = ‖fourier p.mass t‖ := by
  simp [Complex.norm_def,Complex.normSq_apply,(transform _ _).1,(transform _ _).2,
    even_flip,odd_flip]

theorem plus_norm (p q : IntegerLaw) (t : ℝ) :
    ‖fourier (p.plus q).mass t‖ = ‖fourier p.mass t‖ * ‖fourier q.mass t‖ := by
  change ‖fourier (conv p.mass q.mass) t‖ = _
  rw [Contour.mul p.probability.summable q.probability.summable,norm_mul]

theorem pair_norm (U : ℤ → ℝ) (x t : ℝ) (j : ℕ) :
    ‖fourier (pair U x j).mass t‖ = bitNorm (rightArg U x j) t * bitNorm (leftArg U x j) t := by
  rw [pair,plus_norm,flip_norm]
  rfl

end Sampling

end
end HeatKernel.FirstFoot
