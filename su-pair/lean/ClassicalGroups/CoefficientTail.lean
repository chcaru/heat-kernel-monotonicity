/-
The normalized determinant error is summable through every fixed number of derivatives on the small disk.
-/
import ClassicalGroups.SingleShift

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem remainder (w : Range m T z) (hh : tilt m + 1 ≤ m/3) (q : ℕ) :
    |amp m T q - principal m T q| ≤ 14^q * (ell m T / m^2) * exp 36 := by
  let f := fun v : Slice m => term T (q+m) v
  let s := univ.image (unitLift (n:=m+1))
  let κ := ↑(s : Set (Slice m))ᶜ
  let g := fun i : κ => i.val.val
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  have hu := (budget_sum m).mul_left (14^q * (ell m T/m^2))
  have hp := ell_pos w.toScale
  have hb (i : κ) : ‖f i.val‖ ≤ 14^q * (ell m T/m^2) * budget m (g i) := by
    have hv (j : Fin (m+1)) : i.val ≠ unitLift j :=
      fun e => i.property (mem_image.mpr ⟨j,mem_univ _,e.symm⟩)
    rw [Real.norm_eq_abs]
    unfold f term
    rw [abs_mul,abs_exp]
    refine (mul_le_mul_of_nonneg_left (high_energy w hh i.val hv q) (exp_pos _).le).trans_eq ?_
    rw [W]
    unfold g
    have he : exp T * exp (-T) = 1 := by rw [← exp_add];simp
    linear_combination 14^q * (ell m T/m^2) * budget m i.val.val * he
  have hm := Summable.of_norm_bounded (f := fun i : κ => f i.val)
    (hu.summable.comp_injective hg) hb
  have he := HasSum.add_compl (s.hasSum f) hm.hasSum
  have ha : amp m T q = (-1:ℝ)^m * ∑' v : Slice m, f v := by
    rw [amp,total,mul_assoc,← tsum_mul_left];rfl
  have hs : principal m T q = (-1:ℝ)^m * ∑ v ∈ s, f v := by
    rw [← single_shift m q w.pos]
    unfold s
    rw [sum_image inj_lift.injOn]
  rw [ha,hs,he.tsum_eq,← mul_sub,add_sub_cancel_left,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hm.norm).trans ?_
  refine (hm.norm.tsum_le_tsum_of_inj g hg (fun _ _ => mul_nonneg (by positivity)
    (budget_nn _)) hb hu.summable).trans ?_
  rw [hu.tsum_eq]
  exact mul_le_mul_of_nonneg_left (mass_le w.rank) (by positivity)
end
end HeatKernel.FirstFoot.Layer
