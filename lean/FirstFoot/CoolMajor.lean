/-
A quantitative majorization inequality at any two positive times.
-/
import FirstFoot.CoolLinear

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n k : ℕ} (X Y : Trajectory n) {R C t : ℝ}

theorem block_compare (hR : 0 < R) (hc : 0 ≤ C)
    (he : ∀ J ∈ sets n k, block n (X.X R) (Y.X R) J ≤ C*model n R)
    {I : Finset ℕ} (hi : I ∈ sets n k) (ht : 0 ≤ t) (hl : t ≤ R) :
    block n (X.X t) (Y.X t) I ≤ C*model n t := by
  let w := fun I t => block n (X.X t) (Y.X t) I - C*model n t
  let v := fun I t => block n (X.v t) (Y.v t) I - C*speed n t
  let f := fun I t => block n (X.F t) (Y.F t) I - C*second n t
  apply sub_nonpos.mp
  refine barrier (sets n k) w v f hR ?_ ?_ ?_ ?_ ?_ ?_ I hi t ⟨ht,hl⟩
  · exact fun J _ => (block_cont X Y J).sub (continuousOn_const.mul (model_cont n))
  · intro J _
    simp [w,block,dev,mean,diff,model,X.zero,Y.zero]
  · exact fun J hj => sub_nonpos.mpr (he J hj)
  · intro J _ s hs
    exact (block_d (n := n) (A := X.X) (B := Y.X)
      (fun i => X.velocity i s hs) (fun i => Y.velocity i s hs) J).fun_sub
        ((model_d n hs).const_mul C)
  · intro J _ s hs
    exact (block_d (n := n) (A := X.v) (B := Y.v)
      (fun i => X.accel i s hs) (fun i => Y.accel i s hs) J).fun_sub
        ((speed_d n hs).const_mul C)
  intro J hj x hx hp hm
  have h := of_trajectory X hx
  have hu := block_accel h (of_trajectory Y hx) hj
    (fun K hk => (sub_le_sub_iff_right _).mp (hm K hk))
  have hn : (0:ℝ) < n := by exact_mod_cast h.pos
  have hr : 0 < rate n x := mul_pos (mul_pos two_pos (stiffness_pos hx)) hn
  apply sub_pos.mpr
  calc
    _ ≤ C*(rate n x*model n x) := mul_le_mul_of_nonneg_left (model_bound n hx) hc
    _ = rate n x*(C*model n x) := by ring
    _ < _ := (mul_lt_mul_of_pos_left (sub_pos.mp hp) hr).trans_le hu

/-- All sums of k coordinates are bounded by the largest such sum
at the later time, with a common explicit factor independent of k. -/
theorem majorization (ht : 0 < t) (hl : t ≤ R) {I : Finset ℕ} (hi : I ∈ sets n k) :
    ∃ J ∈ sets n k, block n (X.X t) (Y.X t) I/t ≤
      block n (X.X R) (Y.X R) J/R * exp (-2*q n*(ct t-ct R)) := by
  obtain ⟨J,hj,hm⟩ := (sets n k).exists_max_image (block n (X.X R) (Y.X R)) ⟨I,hi⟩
  have hR := ht.trans_le hl
  have hp := (X.row R hR).degree_pos hR
  have hn := nonneg hp hj hm
  have hz := model_pos n hR
  refine ⟨J,hj,?_⟩
  have he := block_compare X Y hR (div_nonneg hn hz.le)
    (fun K hk => (hm K hk).trans_eq (div_mul_cancel₀ _ hz.ne').symm) hi ht.le hl
  rw [div_le_iff₀ ht,mul_sub,exp_sub]
  refine he.trans_eq ?_
  unfold model factor
  rw [div_mul_eq_div_div]
  ring

end Cooling

end
end HeatKernel.FirstFoot
