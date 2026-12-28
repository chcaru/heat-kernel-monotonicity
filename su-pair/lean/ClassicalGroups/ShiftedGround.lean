/-
Only the shortest lift on the separated index contributes above the confluence order.
-/
import ClassicalGroups.BankSeries

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


def term (T : ℝ) (p : ℕ) (v : Slice m) :=
  exp T * piece v T p

theorem sharp_term (m p : ℕ) (T : ℝ) :
    term T p (unitLift (0:Fin (m+1))) = B p m (1:ℝ) T := by
  rw [term,piece,priced,mul_one,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]
  have he := Matrix.det_updateCol_sum (1:Matrix (Fin (m+1)) (Fin (m+1)) ℝ) 0
    (fun i => B p (consecutive (m+1) i) 1 T)
  rw [Matrix.det_one,smul_eq_mul,mul_one,show consecutive (m+1) 0 = m by simp [consecutive]] at he
  refine Eq.trans ?_ he
  congr 1
  ext i j : 1
  cases j using Fin.cases with
  | zero => simp [jet,unitLift,Winding.single,Matrix.one_apply]
  | succ j =>
    have hi : consecutive (m+1) j.succ = consecutive m j := by
      unfold consecutive;simp;omega
    simp only [jet,Matrix.of_apply,Fin.succ_ne_zero,if_false,unitLift,Winding.single,
      Int.cast_zero,index,Fin.cons_succ,B_zero,← hi,index_inj.eq_iff]
    simp [Matrix.one_apply]

theorem other_zero {p : ℕ} (hp : m < p) (T : ℝ) {i : Fin (m+1)} (hi : i ≠ 0) :
    term T p (unitLift i) = 0 := by
  have he : (jet (unitLift i).val p T).det = 0 := by
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro j
    have h : consecutive (m+1) j ≠ p := by have := index_lt j; omega
    simp [jet,unitLift,Winding.single,hi.symm,B_zero,h]
  rw [term,piece,he,mul_zero,mul_zero]

theorem tail_bound {p : ℕ} (w : Window (m+1) T) (hp : m < p) (hq : p ≤ 2*(m+1))
    (v : Slice m) (hv : v ≠ unitLift 0) :
    ‖term T p v‖ ≤ exp (-T/2) * exp (-cost v.val) := by
  by_cases h : cost v.val - (↑(1:ℤ):ℝ) < 2
  · obtain ⟨i,rfl⟩ := short_one v h
    rw [other_zero hp T (fun e => hv (by rw [e])),norm_zero]
    positivity
  rw [term,piece,Real.norm_eq_abs,abs_mul,abs_mul,abs_exp,abs_exp,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (jet_tight v.val w hq) (by positivity)).trans ?_
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num at h
  nlinarith [w.large]


theorem difference {p : ℕ} (w : Window (m+1) T) (hp : m < p) (hq : p ≤ 2*(m+1)) :
    |exp T * total m T p - B p m (1:ℝ) T| ≤ exp (-T/4) := by
  let s : Finset (Slice m) := {unitLift 0}
  let κ := ↑(s : Set (Slice m))ᶜ
  let g := fun i : κ => i.val.val
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  have hu := (gauss (m+1)).mul_left (exp (-T/2))
  have hb := fun i : κ => tail_bound w hp hq i.val (fun e => i.property (mem_singleton.mpr e))
  have hm := Summable.of_norm_bounded (f := fun i : κ => term T p i.val)
    (hu.summable.comp_injective hg) hb
  have he := HasSum.add_compl (s.hasSum (term T p)) hm.hasSum
  rw [total,← tsum_mul_left,← sharp_term]
  change |∑' v : Slice m, term T p v - _| ≤ _
  rw [he.tsum_eq,show ∑ v ∈ s, term T p v = term T p (unitLift (0:Fin (m+1))) from
    sum_singleton _ _,add_sub_cancel_left,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hm.norm).trans ?_
  exact (hm.norm.tsum_le_tsum_of_inj g hg (fun _ _ => by positivity) hb
    hu.summable).trans (hu.tsum_eq.trans_le w.mass)
end
end HeatKernel.FirstFoot.EdgeJets
