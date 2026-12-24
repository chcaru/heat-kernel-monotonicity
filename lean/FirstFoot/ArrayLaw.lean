/-
The two centered exponent laws of a canonical product and its reciprocal.
-/
import FirstFoot.PairedTails

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open IntegerLaw

namespace OrderedLift

variable {X : ℤ → ℝ} {n : ℕ} {T c θ : ℝ} (hr : OrderedLift n T X) (ht : 0 < T)

def bits (c : ℝ) : IntegerLaw :=
  ((active_bern (hr.right_sum ht c)).plus (active_bern (hr.left_sum ht c)).flip).law

theorem bits_zero (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) : 0 < (hr.bits ht c).mass 0 :=
  ((active_bern (hr.right_sum ht c)).plus (active_bern (hr.left_sum ht c)).flip).mass_zero

theorem bits_ref (hr : OrderedLift n T X) (ht : 0 < T) (hc : Covered X c) :
    (hr.bits ht c).Reference :=
  (active_bern (hr.right_sum ht c)).reference (active_bern (hr.left_sum ht c))
    (fun j => match_bern _ _ (hc.arg j)) (fun j => bern_sym (exp_pos (leftArg X c j)))

theorem bits_face (hr : OrderedLift n T X) (ht : 0 < T) (c : ℝ) (hθ : θ ∈ Set.Ioo 0 π) :
    (hr.bits ht c).Faces θ (centeredPhase X c θ) := by
  unfold bits
  exact Active.faces _ (fun j => (bern_face hθ (rightArg X c j)).plus
    (bern_face hθ (leftArg X c j)).flip) (hr.paired_phase ht c hθ).tendsto_sum_nat

theorem right_order (hr : OrderedLift n T X) (c : ℝ) (j : ℕ) :
    rightArg X c j ≤ rightArg X c 0 :=
  sub_le_sub_left (hr.strict.monotone (by omega)) _

theorem left_order (hr : OrderedLift n T X) (c : ℝ) (j : ℕ) :
    leftArg X c j ≤ leftArg X c 0 :=
  sub_le_sub_right (hr.strict.monotone (by omega)) _

theorem right_geo (hr : OrderedLift n T X) (hi : Inside X c) (j : ℕ) :
    exp (rightArg X c j) ∈ Set.Ioo 0 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr ((hr.right_order c j).trans_lt (by
    simpa [rightArg] using hi.2))⟩

theorem left_geo (hr : OrderedLift n T X) (hi : Inside X c) (j : ℕ) :
    exp (leftArg X c j) ∈ Set.Ioo 0 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr ((hr.left_order c j).trans_lt (by
    simpa [leftArg] using hi.1))⟩

theorem forward (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    Active (fun j => geom (hr.right_geo hi j)) :=
  active_geom (hr.right_sum ht c) (hr.right_geo hi) (hr.right_order c)

theorem backward (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    Active (fun j => geom (hr.left_geo hi j)) :=
  active_geom (hr.left_sum ht c) (hr.left_geo hi) (hr.left_order c)

def poles (hi : Inside X c) : IntegerLaw :=
  ((hr.forward ht hi).plus (hr.backward ht hi).flip).law

theorem poles_zero (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    0 < (hr.poles ht hi).mass 0 :=
  ((hr.forward ht hi).plus (hr.backward ht hi).flip).mass_zero

theorem poles_ref (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) (hc : Covered X c) :
    (hr.poles ht hi).Reference :=
  (hr.forward ht hi).reference (hr.backward ht hi)
    (fun j => match_geom _ _ (hc.arg j)) (fun j => geom_sym (hr.left_geo hi j))

theorem poles_face (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c)
    (hθ : θ ∈ Set.Ioo 0 π) :
    (hr.poles ht hi).Faces θ (centeredPhase X c (π-θ)) := by
  have hφ : π-θ ∈ Set.Ioo 0 π := ⟨sub_pos.mpr hθ.2,sub_lt_self _ hθ.1⟩
  unfold poles
  exact Active.faces _ (fun j => (geom_face hθ (hr.right_geo hi j)).plus
    (geom_face hθ (hr.left_geo hi j)).flip) (hr.paired_phase ht c hφ).tendsto_sum_nat

end OrderedLift

end
end HeatKernel.FirstFoot
