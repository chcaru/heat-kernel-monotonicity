/-
The moving lower endpoint and the contour parameter.
-/
import ClassicalGroups.DiagonalCircle

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def eta (m : ℕ) := (32*log m/m)^((2:ℝ)/3)
def trim (m : ℕ) := (32*log m/m)^((1:ℝ)/3)/2
def radius (x : ℝ) := (1-x)/(1+x)
def delta (m : ℕ) (z : ℝ) := 1/(m*(z-4)^((3:ℝ)/2))

theorem width_sq (m : ℕ) : 4*trim m^2 = eta m := by
  have hp : 0 ≤ 32*log m/m := by have := log_natCast_nonneg m;positivity
  rw [trim,eta,div_pow,← rpow_mul_natCast hp]
  norm_num
  ring

theorem width_cube (hm : 0 < m) : m*trim m^3 = 4*log m := by
  have hp : 0 ≤ 32*log m/m := by have := log_natCast_nonneg m;positivity
  rw [trim,div_pow,← rpow_mul_natCast hp]
  rw [show 1/3*↑(3:ℕ) = (1:ℝ) by norm_num,rpow_one]
  field_simp
  ring

theorem width_limit : Tendsto trim atTop (𝓝 0) := by
  have hh : Tendsto (fun m : ℕ => 32*log m/m) atTop (𝓝 (0:ℝ)) := by
    simpa [Function.comp_def,← mul_div_assoc] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 32
  unfold trim
  simpa [zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] using
    (hh.rpow_const (p:=(1:ℝ)/3) (Or.inr (by norm_num))).div_const 2

structure Range (m : ℕ) (T z : ℝ)  : Prop extends Scale m T z where
  large : 1 ≤ log m
  short : trim m ≤ 1/4
  inside : 4+eta m ≤ z

theorem full_range :
    ∀ᶠ m : ℕ in atTop, ∀ z : ℝ, 4+eta m ≤ z → z ≤ 12 → Range m (m*z/2) z := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 1),
    width_limit.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with m hm hl hs
  intro z hz hu
  have hi : 1 ≤ log m := hl
  have hh : 0 < log m := by linarith
  have he : 0 < eta m := by unfold eta;positivity
  exact ⟨⟨hm,by linarith,hu,by ring⟩,hi,le_of_lt hs,hz⟩
end
end HeatKernel.FirstFoot.Layer
