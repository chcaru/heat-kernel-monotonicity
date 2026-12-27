/-
After scaling, a shifted derivative sequence retains just its leading entry.
-/
import FirstFoot.SliceTilt

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

theorem ladder_limit (c : ℝ) (f : ℕ → ℝ) (b a : ℕ) :
    Tendsto (fun t : ℝ => ladder (c*(2*t)) f b a / (2*t)^b)
      atTop (𝓝 (c^b*f a)) := by
  induction b generalizing a with
  | zero => simpa only [ladder,pow_zero,div_one,one_mul] using
      (tendsto_const_nhds (x := f a) (f := atTop (α := ℝ)))
  | succ b ih =>
    have hh := ((ih (a+1)).mul reciprocal).add ((ih a).const_mul c)
    rw [mul_zero,zero_add,← mul_assoc,← pow_succ'] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [ladder,pow_succ]
    field_simp

theorem scaled_limit {f : ℝ → ℝ} {r : ℝ} {b d : ℕ} (hb : b ≤ d)
    (h : Tendsto (fun t : ℝ => f t / (2*t)^b) atTop (𝓝 r)) :
    Tendsto (fun t : ℝ => f t / (2*t)^d) atTop (𝓝 (if b=d then r else 0)) := by
  rcases hb.eq_or_lt with rfl|hb
  · simpa only [if_true] using h
  rw [if_neg hb.ne]
  have he := h.mul (reciprocal.pow (d-b))
  rw [zero_pow (by omega),mul_zero] at he
  apply he.congr'
  filter_upwards with t
  rw [div_pow,one_pow,div_mul_div_comm,mul_one,← pow_add,Nat.add_sub_of_le hb.le]

end SliceLimit

end
end HeatKernel.FirstFoot
