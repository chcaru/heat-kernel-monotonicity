/-
Freeze the smaller gap at its final value and integrate the force difference.
-/
import FirstFoot.GapPressure

open Finset Real Filter Set
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

def work (g d : ℝ) := force g*d+4*(pressure (g+d)-pressure g)

def loss (d : ℝ) := 1-exp (-d)

variable {x g d : ℝ}

theorem loss_nonneg (hd : 0 ≤ d) : 0 ≤ loss d :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hd))

theorem loss_lt (d : ℝ) : loss d < 1 := sub_lt_self _ (exp_pos _)

theorem loss_quadratic (hd : 0 ≤ d) : loss d+(loss d)^2/2 ≤ d := by
  let H := fun t => t-(loss t+(loss t)^2/2)
  have h (t : ℝ) : HasDerivAt H ((loss t)^2) t := by
    have hl : HasDerivAt loss (exp (-t)) t := by
      apply (((hasDerivAt_id' t).neg.exp).const_sub 1).congr_deriv
      dsimp
      ring
    apply ((hasDerivAt_id' t).fun_sub (hl.fun_add ((hl.fun_pow 2).div_const 2))).congr_deriv
    norm_num [loss]
    ring
  have hm : MonotoneOn H (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => (loss t)^2) (convex_Ici _)
      (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).hasDerivWithinAt) (fun _ _ => sq_nonneg _)
  have he : H 0 = 0 := by simp [H,loss]
  have hu := hm self_mem_Ici hd hd
  rw [he] at hu
  exact sub_nonneg.mp hu

theorem frozen (hx : 0 < x) (hxg : x ≤ g) (hd : 0 ≤ d) :
    force g-force (g+d) ≤ force x-force (x+d) := by
  have h (t) (ht : 0 < t) :
      HasDerivAt (fun u => force u-force (u+d)) (-stiffness t - -stiffness (t+d)) t :=
    (force_deriv ht).fun_sub
      (HasDerivAt.comp_add_const t d (force_deriv (add_pos_of_pos_of_nonneg ht hd)))
  have hm : AntitoneOn (fun t => force t-force (t+d)) (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => -stiffness t - -stiffness (t+d)) (convex_Ioi _)
      (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' : 0 < t := interior_subset ht
    exact sub_nonpos.mpr (neg_le_neg (stiffness_anti ht' (add_pos_of_pos_of_nonneg ht' hd)
      (le_add_of_nonneg_right hd)))
  exact hm hx (hx.trans_le hxg) hxg

@[simp] theorem work_zero (g : ℝ) : work g 0 = 0 := by simp [work]

theorem work_deriv (hg : 0 < g) (hd : 0 ≤ d) :
    HasDerivAt (work g) (force g-force (g+d)) d := by
  have h := (deriv (add_pos_of_pos_of_nonneg hg hd)).comp_const_add g d
  apply (((hasDerivAt_id' d).const_mul (force g)).fun_add
    ((h.sub_const (pressure g)).const_mul 4)).congr_deriv
  ring

end Pressure

end
end HeatKernel.FirstFoot
