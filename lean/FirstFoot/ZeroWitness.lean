/-
Positive ordinary-ray witnesses for the three Gaussian banks.
-/
import FirstFoot.ZeroOrientation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

open Terminal

variable {m r σ : ℕ} {y : ℝ}

theorem witness (f : Heat m) {x w : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hw : ∀ t, 0 < w t)
    (hh : Tendsto (fun t => w t*f.eval t (x t)) atTop (𝓝 a)) : Positive f := by
  obtain ⟨t,ht,hv⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hh.eventually (lt_mem_nhds ha))).exists
  exact ⟨t,x t,ht,pos_of_mul_pos_right hv (hw t).le⟩

theorem positive_common (m σ : ℕ) (y : ℝ) : Positive (bank m σ y 0) := by
  apply witness _ (x := fun _ => 0) (w := fun _ => 1) (profile_pos m) (fun _ => one_pos)
  have hh := common_limit (v := 0) σ (by simp) (consecutive m)
  simp only [one_mul,trace_eval,bank]
  simp only [zero_mul] at hh
  exact hh

theorem positive_one (m σ : ℕ) (hy : 0 < y) (hd : |2*y| < 1) :
    Positive (bank m σ y 1) := by
  apply witness _ (x := fun t => 2*y*t) (w := fun t => exp (t*cost (2*y) y))
    (mul_pos (pow_pos hy m) (profile_pos m)) (fun _ => exp_pos _)
  simp only [value_order]
  simpa only [source,wave,Int.natAbs_zero,mul_zero,pow_zero,one_mul,Int.cast_zero,zero_add]
    using one_top (l := 0) (y := y) σ hd (by simp) (le_refl m)

theorem positive_two (m σ : ℕ) (hy : 0 < y) (hd : |2*y| < 1) :
    Positive (bank m σ y 2) :=
  witness _ (x := fun t => 2*y*t) (w := fun t => (exp (t*cost (2*y) y))^2)
    (mul_pos (pow_pos (pow_pos hy m) 2) (profile_pos m)) (fun _ => by positivity)
    (two_top m σ hd)

theorem small_foot (hm : 3 ≤ m) : |2*foot (m+1)| < 1 := by
  have hp := (Terminal.foot_range hm).1
  rw [abs_of_pos (by positivity),foot,Nat.cast_succ,add_sub_cancel_right,← mul_div_assoc]
  have hm' : (3:ℝ) ≤ m := by exact_mod_cast hm
  exact (div_lt_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)

end ThetaRows

end
end HeatKernel.FirstFoot
