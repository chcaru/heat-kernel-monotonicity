/-
Real comparison by integrating the bounds on occupation means.
-/
import FirstFoot.SampleMean
import FirstFoot.SampleBound

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {X U : ℤ → ℝ}

theorem radial_self (h : Tails U) (c : ℝ) : radial h c c = 1 :=
  div_self (h.active c).mass_zero.ne'

theorem right_radial (hx : Tails X) (hu : Tails U) (hg : Gaps X U)
    {c x : ℝ} (h : c ≤ x) : radial hx c x ≤ radial hu c x := by
  have hm := monotone_of_hasDerivAt_nonneg
    (fun y => (log_deriv hu c y).fun_sub (log_deriv hx c y))
    (fun y => sub_nonneg.mpr (mean_order hu hx hg y).1)
  have ha := hm h
  simp only [radial_self,sub_self] at ha
  exact (log_le_log_iff (radial_pos _ _ _) (radial_pos _ _ _)).mp (sub_nonneg.mp ha)

theorem left_radial (hx : Tails X) (hu : Tails U) (hg : Gaps X U)
    {c x : ℝ} (h : x ≤ c) : exp (x-c) * radial hx c x ≤ radial hu c x := by
  have hm := monotone_of_hasDerivAt_nonneg
    (fun y => ((log_deriv hx c y).fun_add (hasDerivAt_id' y)).fun_sub (log_deriv hu c y))
    (fun y => sub_nonneg.mpr (mean_order hu hx hg y).2)
  have ha := hm h
  simp only [radial_self,log_one,zero_add,sub_zero] at ha
  apply (log_le_log_iff (mul_pos (exp_pos _) (radial_pos _ _ _)) (radial_pos _ _ _)).mp
  rw [log_mul (exp_pos _).ne' (radial_pos _ _ _).ne',log_exp]
  linarith only [ha]

theorem cloud_compare {x y D : ℝ} (hx : Tails X) (hu : Tails U)
    (hh : ∀ i, |(x-X i)-(y-U i)| ≤ D) :
    cloud U y ≤ exp D * cloud X x := by
  refine hasSum_le ?_ (cloud_sum hu _) ((cloud_sum hx _).mul_left (exp D))
  intro i
  rw [fall,fall,← exp_add,exp_le_exp]
  linarith only [abs_sub_abs_le_abs_sub (x-X i) (y-U i),hh i]

theorem cloud_bound {n : ℕ} {T : ℝ} (hr : OrderedLift n T X)
    (ht : 0 < T) (hx : Tails X) (hu : Tails U) (hg : Gaps X U) (x : ℝ) :
    cloud U x ≤ exp (2*T) * cloud X x := by
  apply cloud_compare hx hu
  intro i
  have hn := hr.degree_pos ht
  have he := hr.strict.monotone (show i ≤ i-1+n by omega)
  rw [hr.shift] at he
  rw [abs_le]
  constructor <;> linarith only [he,ht,(hg i).1,(hg i).2]

theorem cloud_period {n : ℕ} {T : ℝ} (hr : OrderedLift n T X) (x : ℝ) :
    cloud X (x+2*T) = cloud X x := by
  unfold cloud
  rw [← (Equiv.addRight (n:ℤ)).tsum_eq (fun i => fall (x+2*T-X i))]
  refine tsum_congr fun i => ?_
  change fall (x+2*T-X (i+n)) = _
  rw [hr.shift,add_sub_add_right_eq_sub]

end Sampling

end
end HeatKernel.FirstFoot
