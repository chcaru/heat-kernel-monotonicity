/-
A uniform contrast estimate, first for general marks and then for the two used here.
-/
import FirstFoot.SharpBound

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sharp

open Gaussian Wronskians Laurent Contour Terminal

variable {m : ℕ} {t y : ℝ}

def guardTotal (m : ℕ) (y t : ℝ) :=
  (48/pace y)*exp (-(pace y/4)*t)*(value m y y t + value m y (1-pace y/4) t)

theorem guard_sum (m : ℕ) (ht : 0 < t) (y : ℝ) :
    HasSum (guardSum m t y) (guardTotal m y t) :=
  ((mass_sum m ht y y).add (mass_sum m ht y (1-pace y/4))).mul_left _

theorem guard_limit (d : ℕ) (hy : 0 < y) (hu : y < 1) :
    Tendsto (guardTotal (d+1) y) atTop (𝓝 0) := by
  have hz : Tendsto (value (d+1) y y) atTop (𝓝 (y^(d+1)*Terminal.profile (consecutive (d+1)))) := by
    have he := one_top (m := d+1) (l := 0) (v := y) (y := y) (d+1) (by rwa [abs_of_pos hy])
      (by rw [Int.cast_zero,zero_add,abs_lt]; constructor <;> linarith) (le_refl (d+1))
    unfold value
    simp only [Mixed.stripped_zero,value_order]
    simpa [source,wave] using he
  have he : 1/2 ≤ 1-pace y/4 ∧ 1-pace y/4 < 1 ∧ y < 1-pace y/4 := by
    unfold pace
    constructor <;> [linarith; constructor <;> linarith]
  have hp := (value_next d he.1 he.2.1 hy he.2.2).limit (sub_pos.mpr he.2.1)
  have hc := pace_pos hu
  have ha := ((tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < pace y/4))).const_mul (48/pace y)).mul (hz.add hp)
  unfold guardTotal
  simpa only [Function.comp_apply,id_eq,mul_zero,zero_mul,neg_mul] using ha

theorem remainder (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    {φ : ℤ → ℝ} {a : ℝ} (hs : HasSum (fun k => φ k * diff m t y k) a)
    (hp : ∀ k, k ≠ 0 → |φ k| ≤ 6*t*|(k:ℝ)|) :
    ‖exp (pace y*t) * (a - φ 1 * diff m t y 1)‖ ≤ guardTotal m y t := by
  have hd := (hs.sub (hasSum_ite_eq (1:ℤ) (φ 1 * diff m t y 1))).mul_left (exp (pace y*t))
  have hu' := hd.summable.norm
  have hg := guard_sum m ht y
  rw [← hd.tsum_eq,← hg.tsum_eq]
  refine (norm_tsum_le_tsum_norm hu').trans (hu'.tsum_le_tsum (fun k => ?_) hg.summable)
  have hc := pace_pos hu
  have hh : 0 ≤ guardSum m t y k :=
    mul_nonneg (by positivity) (add_nonneg (mass_pos hm ht hy hu k _).le (mass_pos hm ht hy hu k _).le)
  by_cases hk : k = 1
  · subst k
    simpa using hh
  rw [if_neg hk,sub_zero]
  by_cases h0 : k = 0
  · subst k
    have he := le_antisymm (diff_nonpos hm ht hy hu le_rfl) (diff_nonneg hm ht hy hu le_rfl)
    simpa [he] using hh
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact bound hm ht hy hu hk (hp k h0)

theorem residual_limit (d : ℕ) (hy : 0 < y) (hu : y < 1)
    {φ : ℝ → ℤ → ℝ} {a : ℝ → ℝ}
    (hs : ∀ t, 0 < t → HasSum (fun k => φ t k * diff (d+1) t y k) (a t))
    (hp : ∀ t, 1 ≤ t → ∀ k, k ≠ 0 → |φ t k| ≤ 6*t*|(k:ℝ)|) :
    Tendsto (fun t => scale (pace y) d t * (a t - φ t 1 * diff (d+1) t y 1))
      atTop (𝓝 0) := by
  have he : Tendsto (fun t => exp (pace y*t) * (a t - φ t 1 * diff (d+1) t y 1))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (guard_limit d hy hu)
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht' := zero_lt_one.trans_le ht
    exact remainder (by omega) ht' hy hu (hs t ht') (hp t ht)
  have hh := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow d).mul he
  rw [mul_zero] at hh
  exact hh.congr fun t => by unfold scale; ring

end Sharp

end
end HeatKernel.FirstFoot
