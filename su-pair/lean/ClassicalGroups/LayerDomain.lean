/-
Choose one degree threshold valid throughout the specified moving interval.
-/
import ClassicalGroups.GeometricRows

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem eta_pow (m : ℕ) : eta m^((3:ℝ)/2) = 32*log m/m := by
  have ha : 0 ≤ 32*log m/m := by have := log_natCast_nonneg m;positivity
  rw [eta,← rpow_mul ha,show (2:ℝ)/3*(3/2) = 1 by norm_num,rpow_one]

theorem delta_positive (w : Scale m T z) : 0 < delta m z := by
  have := sub_pos.mpr w.left
  have := w.rank
  unfold delta
  positivity

theorem delta_lower (w : Scale m T z) : 1/m ≤ 24*delta m z := by
  have hp := sub_pos.mpr w.left
  have ht : (z-4)^((3:ℝ)/2) ≤ 24 := by
    have he : (z-4)^((3:ℝ)/2) = (z-4)*√(z-4) := by
      rw [show (3:ℝ)/2 = 1/2+1 by norm_num,rpow_add hp,rpow_one,← sqrt_eq_rpow,mul_comm]
    have hs : √(z-4) ≤ 3 := by rw [sqrt_le_iff];constructor <;> linarith [w.right]
    rw [he]
    nlinarith [w.right]
  have := w.rank
  rw [delta]
  field_simp
  linarith

theorem delta_upper (w : Range m T z) : delta m z ≤ 1/(32*log m) := by
  have hm := w.rank
  have hp : 0 < log m := by linarith [w.large]
  apply one_div_le_one_div_of_le (by positivity)
  have he := rpow_le_rpow (show 0 ≤ eta m by unfold eta;positivity)
    (show eta m ≤ z-4 by linarith [w.inside]) (by norm_num : (0:ℝ) ≤ 3/2)
  rw [eta_pow,div_le_iff₀ (by positivity),mul_comm _ (m:ℝ)] at he
  exact he

theorem err_delta (w : Scale m T z) : err m z ≤ 36*delta m z := by
  have hm := w.rank
  have hp := sub_pos.mpr w.left
  have hs : √(z-4) ≤ 3 := by rw [sqrt_le_iff];constructor <;> linarith [w.right]
  rw [err_explicit w,delta,show (3:ℝ)/2 = 1/2+1 by norm_num,rpow_add hp,rpow_one,← sqrt_eq_rpow]
  field_simp
  nlinarith [w.right]

structure Domain (m : ℕ) (T z : ℝ) : Prop extends Range m T z where
  tilt_small : tilt m+1 ≤ m/3
  log_small : 256*L*err m z ≤ 1
  uniform : delta m z ≤ 1

theorem eventually_all :
    ∀ᶠ m : ℕ in atTop, ∀ z : ℝ, 4+eta m ≤ z → z ≤ 12 → Domain m (m*z/2) z := by
  filter_upwards [full_range,tilt_limit,
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
      (eventually_ge_atTop (288*L))] with m h ht hL
  intro z hl hu
  have w := h z hl hu
  have he : 288*L ≤ log m := hL
  have ha : 0 < log m := by linarith [w.large]
  have hd := delta_upper w
  have := L_pos
  refine ⟨w,ht,?_,hd.trans ?_⟩
  · refine (mul_le_mul_of_nonneg_left ((err_delta w.toScale).trans
      (mul_le_mul_of_nonneg_left hd (by norm_num))) (by positivity : 0 ≤ 256*L)).trans ?_
    field_simp
    linarith
  rw [div_le_one (by positivity)]
  linarith [w.large]
end
end HeatKernel.FirstFoot.Layer
