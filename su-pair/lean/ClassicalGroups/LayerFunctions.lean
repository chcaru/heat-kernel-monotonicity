/-
The scaled logarithm and its first two derivatives, including the exact zero slope.
-/
import ClassicalGroups.BoundedLayer

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
def height (m : ℕ) (T w : ℝ) := profileLog m T (w/m)
def gradient (m : ℕ) (T w : ℝ) := deriv (profileLog m T) (w/m)
def hessian (m : ℕ) (T w : ℝ) := iteratedDeriv 2 (profileLog m T) (w/m)/m
def approx (m : ℕ) (z : ℝ) := -curvature z + amplitude z/m

namespace Data
theorem coordinate (hw : w ∈ Set.Icc 0 H) : w/m ∈ Set.Icc 0 (H/m) :=
  ⟨div_nonneg hw.1 (by positivity),div_le_div_of_nonneg_right hw.2 (by positivity)⟩

variable (W : Data m T z H C)
include W

theorem regular (hw : w ∈ Set.Icc 0 H) : |w/m| < 1/32 :=
  small_open (Set.Icc_subset_Icc_right W.wide (coordinate hw))

theorem value (hw : w ∈ Set.Icc 0 H) : 0 < K m T (w/m) :=
  kernel_positive W.toDomain (W.regular hw)

theorem base : 0 < K m T 0 :=
  kernel_positive W.toDomain (by norm_num)

theorem ratio (hw : w ∈ Set.Icc 0 H) :
    exp (height m T w) = K m T (w/m)/K m T 0 :=
  exp_log (div_pos (W.value hw) W.base)

theorem grad (hw : w ∈ Set.Icc 0 H) :
    gradient m T w = deriv (K m T) (w/m)/K m T (w/m) := by
  have h := (base_deriv (0:Fin (m+1)) W.pos (w/m)).differentiableAt
  rw [gradient,show profileLog m T = fun x => log (K m T x/K m T 0) from rfl,
    deriv.log (h.div_const _) (div_pos (W.value hw) W.base).ne',deriv_div_const,
    div_div_div_cancel_right₀ W.base.ne']

theorem zeroth : height m T 0 = 0 := by simp [height,profileLog,div_self W.base.ne']

theorem first : gradient m T 0 = 0 := by
  have h := EdgeJets.first m W.pos
  rw [J,iteratedDeriv_one] at h
  rw [W.grad ⟨le_rfl,by linarith [W.posH]⟩,zero_div,h,zero_div]

theorem height_d (hw : w ∈ Set.Icc 0 H) :
    HasDerivAt (height m T) (gradient m T w/m) w := by
  have hd := (log_reg W.toDomain (W.regular hw)).differentiableAt.hasDerivAt
  simpa only [mul_one_div] using! hd.comp (h := fun x => x/m) w ((hasDerivAt_id' w).div_const _)

theorem gradient_d (hw : w ∈ Set.Icc 0 H) :
    HasDerivAt (gradient m T) (hessian m T w) w := by
  have hd := step (log_reg W.toDomain (W.regular hw)) 1
  rw [iteratedDeriv_one] at hd
  simpa only [mul_one_div] using! hd.comp (h := fun x => x/m) w ((hasDerivAt_id' w).div_const _)

theorem hessian_d (hw : w ∈ Set.Icc 0 H) :
    HasDerivAt (hessian m T) (iteratedDeriv 3 (profileLog m T) (w/m)/m/m) w := by
  have hd := step (log_reg W.toDomain (W.regular hw)) 2
  simpa only [mul_one_div] using!
    (hd.comp (h := fun x => x/m) w ((hasDerivAt_id' w).div_const _)).div_const (m:ℝ)

end Data
end
end HeatKernel.FirstFoot.Layer
