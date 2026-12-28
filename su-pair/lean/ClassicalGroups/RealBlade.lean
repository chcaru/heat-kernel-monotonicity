/-
The real Clifford relation for skew four by four matrices.
-/
import ClassicalGroups.TwoSigns

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

variable {u v w : Space}

theorem real_conj (h : T u = u) (i) : conj (c u i) = c u (mate i) := by
  rw [← h,c_mate,starRingEnd_self_apply,h]

theorem fixed_pair (hu : T u = u) (hv : T v = v) :
    conj ⟪u,v⟫_ℂ = ⟪u,v⟫_ℂ := by rw [← T.form,hu,hv]

theorem fixed_add (hu : T u = u) (hv : T v = v) : T (u+v) = u+v :=
  (T.add ..).trans (by rw [hu,hv])

theorem fixed_sub (hu : T u = u) (hv : T v = v) : T (u-v) = u-v := by
  apply add_right_cancel (b := T v)
  rw [← T.add,sub_add_cancel,hu,hv,sub_add_cancel]

set_option maxHeartbeats 700000 in
theorem real_square (hu : T u = u) :
    extPlane u * star (extPlane u) = pf u • (1 : Mat 4) := by
  have hs : star (extPlane u) = -pack (fun i => c u (mate i)) := by
    rw [← skew_pack]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [extPlane,pack,star_apply,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.tail_cons,real_conj hu]
  rw [hs]
  have he : pack (fun i => c u (mate i)) =
      !![0, c u 3,c u 4,c u 5; -c u 3,0,c u 2,-c u 1;
        -c u 4,-c u 2,0,c u 0; -c u 5,c u 1,-c u 0,0] := rfl
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_four,extPlane,pack,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.tail_cons,pf] <;> ring

theorem clifford (hu : T u = u) (hv : T v = v) :
    extPlane u * star (extPlane v) + extPlane v * star (extPlane u) =
      ⟪u,v⟫_ℂ • (1 : Mat 4) := by
  have hh := real_square (fixed_add hu hv)
  rw [plane_add,star_add,add_mul,mul_add,mul_add,real_square hu,real_square hv] at hh
  rw [← hu,pf_pair,hu,sub_smul,sub_smul,← hh]
  abel
end
end HeatKernel.FirstFoot.Cover
