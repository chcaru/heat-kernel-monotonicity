/-
The Taylor coefficient of a determinant with one separated column.
-/
import ClassicalGroups.EdgeKernel

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


theorem B_series (r : ℕ) (k T D : ℝ) :
    HasSum (fun q => B q r k T * D^q) ((k+D)^r * exp ((-2*T*k)*D)) := by
  have ha : HasSum (fun l : ℕ => D^l * k^(r-l) * ↑(r.choose l)) ((k+D)^r) := by
    rw [add_comm,add_pow]
    exact hasSum_sum_of_ne_finset_zero fun l h => by
      simp [Nat.choose_eq_zero_of_lt (show r < l by simp at h;omega)]
  have hb := NormedSpace.expSeries_div_hasSum_exp ((-2*T*k)*D)
  rw [← Real.exp_eq_exp_ℝ] at hb
  have hh := hasSum_sum_range_mul_of_summable_norm ha.summable.norm hb.summable.norm
  rw [ha.tsum_eq,hb.tsum_eq] at hh
  refine hh.congr_fun fun q => ?_
  rw [B,sum_mul]
  refine sum_congr rfl fun l hl => ?_
  have hs : D^q = D^l * D^(q-l) := by rw [← pow_add,Nat.add_sub_of_le (by simp at hl; omega)]
  rw [hs,mul_pow]
  ring

def jet (v : Fin (m+1) → ℤ) (q : ℕ) (T : ℝ) :=
  Matrix.of fun i j => B (if j = 0 then q else index m j)
    (consecutive (m+1) i) (v j:ℝ) T

theorem opened_minor (v : Fin (m+1) → ℤ) (q : ℕ) (T D : ℝ) (i : Fin (m+1)) :
    (openJets v T D).submatrix i.succAbove Fin.succ =
    (jet v q T).submatrix i.succAbove Fin.succ := by
  ext k l : 1
  simp [openJets,jet,column]

theorem jet_series (v : Fin (m+1) → ℤ) (T D : ℝ) :
    HasSum (fun q => (jet v q T).det * D^q) (openJets v T D).det := by
  rw [Matrix.det_succ_column_zero]
  have hh := hasSum_sum (s := univ) (fun i _ =>
    ((B_series (consecutive (m+1) i) (v 0) T D).mul_left ((-1:ℝ)^i.val)).mul_right
      ((openJets v T D).submatrix i.succAbove Fin.succ).det)
  have he (i : Fin (m+1)) : openJets v T D i 0 =
      ((v 0:ℝ)+D)^(consecutive (m+1) i) * exp (-2*T*v 0*D) := by
    simp [openJets,column]
  simp only [he]
  refine hh.congr_fun fun q => ?_
  rw [Matrix.det_succ_column_zero,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [opened_minor v q T D i]
  simp only [jet,Matrix.of_apply,if_true]
  ring
end
end HeatKernel.FirstFoot.EdgeJets
