/-
After extraction of the edge jets only the shifted head contributes at unit cost.
-/
import ClassicalGroups.CompactEdge

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}


theorem tail_entry (w : Range (m+1) T) (hq : 0 < q)
    (v : Slice m) (hv : v ≠ unitLift 0) :
    ‖term T (m+q) v‖ ≤ (12^q * exp (exponent T)) * exp (-cost v.val) := by
  by_cases h : cost v.val - (↑(1:ℤ):ℝ) < 2
  · obtain ⟨i,rfl⟩ := short_one v h
    rw [other_zero (by omega) T (fun e => hv (by rw [e])),norm_zero]
    positivity
  rw [term,piece,Real.norm_eq_abs,abs_mul,abs_mul,abs_exp,abs_exp,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (jet_all v.val w (j:=q) le_rfl) (by positivity)).trans ?_
  norm_num at h
  have he := mul_le_mul_of_nonneg_left (gap w (by linarith : 3 ≤ cost v.val)
    (by linarith : T-1 ≤ T)) (by positivity : 0 ≤ (12:ℝ)^q)
  rw [← exp_add,show T+-T*cost v.val = -T*(cost v.val-1) by ring]
  linarith only [he]

theorem difference (w : Range (m+1) T) (hq : 0 < q) :
    |exp T * total m T (m+q) - B (m+q) m (1:ℝ) T| ≤
      12^q * exp (exponent T) * exp ↑(m+1:ℕ) := by
  let s : Finset (Slice m) := {unitLift 0}
  let κ := ↑(s : Set (Slice m))ᶜ
  let g := fun i : κ => i.val.val
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  have hu := (gauss (m+1)).mul_left (12^q * exp (exponent T))
  have hb := fun i : κ => tail_entry w hq i.val (fun e => i.property (mem_singleton.mpr e))
  have hm := Summable.of_norm_bounded (f := fun i : κ => term T (m+q) i.val)
    (hu.summable.comp_injective hg) hb
  have he := HasSum.add_compl (s.hasSum (term T (m+q))) hm.hasSum
  rw [total,← tsum_mul_left,← sharp_term]
  change |∑' v : Slice m, term T (m+q) v - _| ≤ _
  rw [he.tsum_eq,show ∑ v ∈ s, term T (m+q) v = term T (m+q) (unitLift (0:Fin (m+1))) from
    sum_singleton _ _,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hm.norm).trans ?_
  exact (hm.norm.tsum_le_tsum_of_inj g hg (fun _ _ => by positivity) hb
    hu.summable).trans (hu.tsum_eq.trans_le (mul_le_mul_of_nonneg_left (theta_bound _) (by positivity)))

theorem core_start (w : Range (m+1) T) (hq : 0 < q) :
    |core m T (m+q) - P (m+q) m T| ≤
      (↑(m+q).factorial:ℝ)/(2*T)^(m+q) * (12^q*exp (exponent T)*exp ↑(m+1:ℕ)) := by
  have he : P (m+q) m T = ↑(m+q).factorial / (-2*T)^(m+q) * B (m+q) m (1:ℝ) T := by
    apply Complex.ofReal_injective
    rw [← lag_model (by omega),← reversal_B (by omega) w.pos]
    simp [B]
  rw [he,core,← mul_sub,abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ (↑(m+q).factorial:ℝ)),
    abs_pow,abs_mul,abs_neg,abs_of_pos w.pos,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have := w.pos
  exact mul_le_mul_of_nonneg_left (difference w hq) (by positivity)
end
end HeatKernel.FirstFoot.EarlyPeak
