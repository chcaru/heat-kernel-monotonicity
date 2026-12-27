/-
Exponential moments on a neighborhood suffice for Laurent calculus.
-/
import FirstFoot.MixedEquation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

variable {a b c r x : ℝ} {f : Coeff}

theorem moment_bound (hr : 0 < r) (f : Coeff) (x : ℝ) (k : ℤ) :
    |stretch x (D f) k| ≤
      r⁻¹ * (|stretch (x-r) f k| + |stretch (x+r) f k|) := by
  simp only [stretch,D,abs_mul,abs_of_pos (exp_pos _)]
  rw [mul_sub,mul_add (k:ℝ),sub_eq_add_neg,exp_add,exp_add,← add_mul,← mul_add]
  have he : r*|(k:ℝ)| ≤ exp (-(k*r)) + exp (k*r) := by
    rw [← abs_of_pos hr,← abs_mul,abs_of_pos hr,mul_comm r,abs_le]
    constructor <;> linarith [add_one_le_exp (k*r),add_one_le_exp (-(k*r)),
      exp_pos (k*r),exp_pos (-(k*r))]
  rw [← mul_assoc,← mul_assoc r⁻¹,mul_left_comm r⁻¹ (exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_inv_mul_iff₀ hr).mpr he) (exp_pos _).le) (abs_nonneg _)

theorem inside_D (ha : a < x) (hb : x < b)
    (hf : ∀ u ∈ Set.Ioo a b, Summable (stretch (u-c) f)) :
    Summable (stretch (x-c) (D f)) := by
  let r := min (x-a) (b-x) / 2
  have hr : 0 < r := half_pos (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb))
  have hl : x-r ∈ Set.Ioo a b :=
    ⟨by unfold r; linarith [min_le_left (x-a) (b-x)],by linarith⟩
  have hu : x+r ∈ Set.Ioo a b :=
    ⟨by linarith,by unfold r; linarith [min_le_right (x-a) (b-x)]⟩
  apply Summable.of_norm_bounded (((hf _ hl).abs.add (hf _ hu).abs).mul_left r⁻¹)
  intro k
  simpa only [Real.norm_eq_abs,sub_right_comm x c r,sub_add_eq_add_sub] using
    moment_bound hr f (x-c) k

def stripSet (a b : ℝ) := Complex.re ⁻¹' Set.Ioo a b

theorem strip_open (a b : ℝ) : IsOpen (stripSet a b) :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem strip_connected (a b : ℝ) : IsPreconnected (stripSet a b) :=
  ((convex_Ioo a b).linear_preimage Complex.reLm).isPreconnected

theorem strip_bound {z : ℂ} (hz : z ∈ stripSet a b) (k : ℤ) :
    ‖term c f k z‖ ≤ |stretch (a-c) f k| + |stretch (b-c) f k| := by
  rw [term_norm]
  simp only [stretch,abs_mul,abs_of_pos (exp_pos _)]
  rcases le_total (k:ℝ) 0 with hk|hk
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_)
      (abs_nonneg _)) (by positivity)
    exact mul_le_mul_of_nonpos_left (sub_le_sub_right hz.1.le _) hk
  refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr ?_) (abs_nonneg _))
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hz.2.le _) hk

end Mixed

end
end HeatKernel.FirstFoot
