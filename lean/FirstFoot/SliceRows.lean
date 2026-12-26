/-
A complementary pair of shifts separates the ordinary jets at zero and one.
-/
import FirstFoot.SliceLeading

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SliceLimit

open Gaussian Wronskians Laurent Contour Terminal

def row (σ d j a b : ℕ) (s t : ℝ) (k : ℕ) :=
  ladder (2*t) (fun r => adjusted σ t (tilt d j s t*t) r k) b a / (2*t)^j

def gain (σ d : ℕ) (s : ℝ) := exp s * wave σ 1 * (-1:ℝ)^d

theorem row_limit (σ d j a b k : ℕ) (s : ℝ) (ha : a ≤ d) (hb : b ≤ j) :
    Tendsto (fun t => row σ d j a b s t k) atTop
      (𝓝 ((if b=j then pivot a k else 0) + if a=d then gain σ d s*fall k b else 0)) := by
  have hl := ladder_limit 1 (fun r => pivot r k) b a
  simp only [one_mul,one_pow] at hl
  have hl' := scaled_limit hb hl
  have hu := ladder_limit (-1) (fall k) a b
  simp only [neg_one_mul] at hu
  have hu' := (scaled_limit ha hu).const_mul (exp s * wave σ 1)
  have he := ((adjusted_cut σ a b k (tilt_limit d j s)).limit).mul (reciprocal.pow j)
  have h := (hl'.add hu').add he
  rw [zero_mul,add_zero,mul_ite,mul_zero,← mul_assoc,show
    exp s * wave σ 1 * (-1:ℝ)^a = gain σ a s from rfl] at h
  rw [show (if a=d then gain σ d s*fall k b else 0) =
    if a=d then gain σ a s*fall k b else 0 by split <;> simp_all only]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [tilt_weight _ _ _ _ ht,row,div_pow,one_pow]
  field_simp
  ring

theorem zero_row (σ d j a k : ℕ) (s : ℝ) (ha : a < d) :
    Tendsto (fun t => row σ d j a j s t k) atTop (𝓝 (pivot a k)) := by
  simpa only [if_true,if_neg ha.ne,add_zero] using row_limit σ d j a j k s ha.le le_rfl

theorem one_row (σ d j b k : ℕ) (s : ℝ) (hb : b < j) :
    Tendsto (fun t => row σ d j d b s t k) atTop (𝓝 (gain σ d s*fall k b)) := by
  simpa only [if_true,if_neg hb.ne,zero_add] using row_limit σ d j d b k s le_rfl hb.le

end SliceLimit

end
end HeatKernel.FirstFoot
