/-
Translation bounds on both tails, including the lines through zeros.
-/
import FirstFoot.SampleDrift
import FirstFoot.SampleGrowth

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {X : ℤ → ℝ} {n : ℕ} {T c : ℝ} {F : ℂ → ℂ} {a d : ℂ}

theorem fourier_le (p : IntegerLaw) (t : ℝ) : ‖fourier p.mass t‖ ≤ 1 := by
  have h := (modes p.probability.summable t).summable.norm
  refine le_trans (norm_tsum_le_tsum_norm h) (le_of_eq (HasSum.tsum_eq ?_))
  refine p.probability.congr_fun fun i => ?_
  simp [abs_of_nonneg (p.positive _)]

theorem canon_le (h : Tails X) (c x t : ℝ) : ‖canon h c (pt x t)‖ ≤ radial h c x := by
  rw [canon_eval,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (radial_pos _ _ _)]
  exact mul_le_of_le_one_right (radial_pos _ _ _).le (fourier_le _ _)

def sizeAt (h : Tails X) (c : ℝ) (F : ℂ → ℂ) (x t : ℝ) :=
  ‖F (pt x t)‖ / radial h c x

local instance diameter : Fact (0 < 2*π) := ⟨by positivity⟩

theorem size_bdd (h : Tails X) (hd : Differentiable ℂ F) (hr : Rolls F)
    (c y : ℝ) : ∃ C : ℝ, ∀ t, sizeAt h c F y t ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_range (onCircle hd hr y).continuous).isBounded.exists_norm_le
  refine ⟨C / radial h c y,fun t => div_le_div_of_nonneg_right (hC _ ?_) (radial_pos _ _ _).le⟩
  exact ⟨t,circle_val hd hr y t⟩

theorem size_one (h : Tails X) (hp : Multiplier (canon h c) n T a)
    (hf : ∀ z : ℂ, F (z+((2*T:ℝ):ℂ)) = a * Complex.exp (n*z) * (F z + d*canon h c z))
    (ha : a ≠ 0) (x t : ℝ) :
    |sizeAt h c F (x+2*T) t - sizeAt h c F x t| ≤ ‖d‖ := by
  have he : radial h c (x+2*T) = ‖a * Complex.exp (n*pt x t)‖ * radial h c x := by
    have hh := congrArg norm (hp x)
    rw [← Complex.ofReal_add,canon_real,canon_real,norm_mul,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (radial_pos _ _ _),abs_of_pos (radial_pos _ _ _),Complex.norm_exp] at hh
    simpa [norm_mul,Complex.norm_exp] using hh
  have hl : ‖a * Complex.exp (n*pt x t)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mul_ne_zero ha (Complex.exp_ne_zero _))
  rw [sizeAt,sizeAt,show pt (x+2*T) t = pt x t + ((2*T:ℝ):ℂ) by simp [pt]; ring,
    hf,norm_mul,he,mul_div_mul_left _ _ hl,← sub_div,abs_div,
    abs_of_pos (radial_pos _ _ _),div_le_iff₀ (radial_pos _ _ _)]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left,norm_mul]
  exact mul_le_mul_of_nonneg_left (canon_le _ _ _ _) (norm_nonneg _)

end Sampling

end
end HeatKernel.FirstFoot
