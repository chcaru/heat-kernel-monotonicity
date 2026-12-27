/-
Contraction of normalized oscillation for two arbitrary equal-size trajectories.
-/
import FirstFoot.CoolBarrier

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n : ℕ} (X Y : Trajectory n) {R C t : ℝ}

theorem compare (hR : 0 < R) (hc : 0 ≤ C)
    (he : ∀ a ∈ pairs n, span (X.X R) (Y.X R) a ≤ C*model n R)
    (a : ℕ × ℕ) (ha : a ∈ pairs n) (ht : 0 ≤ t) (hl : t ≤ R) :
    span (X.X t) (Y.X t) a ≤ C*model n t := by
  let w := fun a t => span (X.X t) (Y.X t) a - C*model n t
  let v := fun a t => span (X.v t) (Y.v t) a - C*speed n t
  let f := fun a t => span (X.F t) (Y.F t) a - C*second n t
  apply sub_nonpos.mp
  refine barrier (pairs n) w v f hR ?_ ?_ ?_ ?_ ?_ ?_ a ha t ⟨ht,hl⟩
  · exact fun b _ => (span_cont X Y b).sub (continuousOn_const.mul (model_cont n))
  · intro b _
    simp [w,span,diff,model,X.zero,Y.zero]
  · exact fun b hb => sub_nonpos.mpr (he b hb)
  · exact fun b _ _ hx => (span_d X Y b hx).fun_sub ((model_d n hx).const_mul C)
  · exact fun b _ _ hx => (span_dd X Y b hx).fun_sub ((speed_d n hx).const_mul C)
  intro b hb x hx hp hm
  have h := of_trajectory X hx
  have hu := accel h (of_trajectory Y hx) hb (fun j hj => (sub_le_sub_iff_right _).mp (hm j hj))
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have hr : 0 < rate n x := mul_pos (mul_pos two_pos (stiffness_pos hx)) hn
  apply sub_pos.mpr
  calc
    _ ≤ C*(rate n x*model n x) := mul_le_mul_of_nonneg_left (model_bound n hx) hc
    _ = rate n x*(C*model n x) := by ring
    _ < _ := (mul_lt_mul_of_pos_left (sub_pos.mp hp) hr).trans_le hu

theorem contraction (hR : 0 < R) (hc : 0 ≤ C)
    (he : ∀ a ∈ pairs n, span (X.X R) (Y.X R) a / R ≤ C)
    (a : ℕ × ℕ) (ha : a ∈ pairs n) (ht : 0 < t) (hl : t ≤ R) :
    span (X.X t) (Y.X t) a/t ≤ C*exp (-2*q n*(ct t-ct R)) := by
  have hp : 0 < factor n R := exp_pos _
  have h (b) (hb : b ∈ pairs n) :
      span (X.X R) (Y.X R) b ≤ C/factor n R*model n R := by
    rw [model,← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hp.ne']
    exact (div_le_iff₀ hR).mp (he b hb)
  rw [div_le_iff₀ ht,mul_sub,exp_sub]
  refine (compare X Y hR (div_nonneg hc hp.le) h a ha ht.le hl).trans_eq ?_
  unfold model factor
  ring

end Cooling

end
end HeatKernel.FirstFoot
