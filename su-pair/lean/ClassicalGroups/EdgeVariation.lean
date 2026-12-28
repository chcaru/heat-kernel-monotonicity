/-
Derivative of the radial slope with its positive factors removed.
-/
import ClassicalGroups.FineLayer

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
def objective (m : ℕ) (T w : ℝ) := radial m T (w/m)/K m T 0
def variation (m : ℕ) (T w : ℝ) := gradient m T w +
  (w-1)*(hessian m T w+unit m*(gradient m T w)^2)
def rateOfChange (m : ℕ) (T w : ℝ) :=
  2*hessian m T w+unit m*(gradient m T w)^2 +
    (w-1)*(iteratedDeriv 3 (profileLog m T) (w/m)/m/m+
      2*unit m*gradient m T w*hessian m T w)

namespace Fine
variable (W : Fine m T z C)
include W

theorem raw_eq (hw : w ∈ Set.Icc (0:ℝ) 1) :
    objective m T =ᶠ[𝓝 w] fun x =>
      (x-1)*gradient m T x/m * exp (height m T x) := by
  have hn := (show ContinuousAt (fun x : ℝ => x/m) w by fun_prop).eventually
    (nearby (W.regular hw))
  filter_upwards [hn] with x hx
  have hp := kernel_positive W.toDomain hx
  have h := (base_deriv (0:Fin (m+1)) W.pos (x/m)).differentiableAt
  unfold objective radial height gradient
  rw [show profileLog m T = fun y => log (K m T y/K m T 0) from rfl,
    deriv.log (h.div_const _) (div_pos hp W.base).ne',deriv_div_const,exp_log (div_pos hp W.base),
    div_div_div_cancel_right₀ W.base.ne']
  have := W.rank
  have := W.base
  field_simp

theorem d_objective (hw : w ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (objective m T) (unit m*exp (height m T w)*variation m T w) w := by
  have hd := ((((hasDerivAt_id' w).sub_const 1).fun_mul (W.gradient_d hw)).div_const
    (m:ℝ)).fun_mul (W.height_d hw).exp
  refine (HasDerivAt.congr_deriv hd ?_).congr_of_eventuallyEq (W.raw_eq hw)
  rw [variation,unit]
  ring

theorem d_variation (hw : w ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt (variation m T) (rateOfChange m T w) w := by
  have hd := (W.gradient_d hw).fun_add (((hasDerivAt_id' w).sub_const 1).fun_mul
    ((W.hessian_d hw).fun_add (((W.gradient_d hw).fun_pow 2).const_mul (unit m))))
  refine hd.congr_deriv ?_
  rw [rateOfChange]
  norm_num
  ring

end Fine
end
end HeatKernel.FirstFoot.Layer
