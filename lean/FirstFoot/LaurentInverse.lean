/-
Exact cancellation between the signed product and its geometric reciprocal.
-/
import FirstFoot.LaurentLog

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def scale (p : IntegerLaw) := (p.mass 0)⁻¹ * p.evenPart π

theorem scale_sum (p : IntegerLaw) : HasSum (base p) (scale p) :=
  (sign_total p).mul_left _

theorem constant_series {f : ℤ → ℝ} {a : ℝ} (hd : D f = 0) (hs : HasSum f a) :
    f = a • point.mass := by
  have hz (k : ℤ) (hk : k ≠ 0) : f k = 0 := by
    have h : (k:ℝ)*f k = 0 := congrFun hd k
    exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hk)
  have he := hs.tsum_eq.symm.trans (tsum_eq_single 0 hz)
  funext k
  by_cases hk : k = 0
  · simp [point,he,hk]
  simp [point,hk,hz k hk]

theorem conv_one (f : ℤ → ℝ) : conv point.mass f = f := by
  funext k
  rw [conv,tsum_eq_single 0]
  · simp [point]
  intro i hi
  simp [point,hi]

theorem conv_cancel {f r g h : ℤ → ℝ} {a : ℝ} (ha : 0 < a)
    (hf : Summable f) (hr : Summable r) (hg : Summable g) (hh : Summable h)
    (hinv : conv f r = a • point.mass) (he : conv f g = conv f h) : g = h := by
  have hv := congrArg (conv r) he
  rw [← conv_assoc hr hf hg,← conv_assoc hr hf hh,conv_comm r f,hinv,smul_conv,
    smul_conv,conv_one,conv_one] at hv
  exact funext fun k => mul_left_cancel₀ ha.ne' (congrFun hv k)

variable {n : ℕ} {T c : ℝ} {X : ℤ → ℝ}

theorem scale_pos (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    0 < scale (hr.bits ht c) :=
  mul_pos (inv_pos.mpr (hr.bits_zero ht _)) (bits_pi hr ht hi)

theorem reciprocal (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    conv (base (hr.bits ht c)) (hr.poles ht hi).mass =
      scale (hr.bits ht c) • point.mass := by
  have hp := base_sum (hr.bits ht c)
  have hq := (hr.poles ht hi).probability
  have hl := logarithm_sum hr ht hi
  have hd : D (base (hr.bits ht c)) = -conv (logarithm X c) (base (hr.bits ht c)) := by
    rw [D_base hr ht hi,neg_neg]
  refine constant_series ?_ (by simpa only [mul_one] using conv_total (scale_sum (hr.bits ht c)) hq)
  rw [D_conv hp hq.summable (base_deriv _) (hr.poles ht hi).integrable,hd,
    ← D_poles hr ht hi,neg_conv,← conv_assoc hp hl hq.summable,
    conv_comm (base (hr.bits ht c)) (logarithm X c),neg_add_cancel]
end Laurent

end
end HeatKernel.FirstFoot
