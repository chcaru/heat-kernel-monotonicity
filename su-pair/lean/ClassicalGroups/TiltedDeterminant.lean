/-
In the determinant the row and column weights cancel exactly.
-/
import ClassicalGroups.ColumnTilt

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem det_ineq (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.det‖ ≤ ∏ j, ∑ i, ‖A i j‖ := by
  rw [Matrix.det_apply,Fintype.prod_sum (κ := fun _ => Fin n) (fun j i => ‖A i j‖)]
  refine (norm_sum_le _ _).trans ?_
  let f : Equiv.Perm (Fin n) ↪ (Fin n → Fin n) :=
    ⟨fun σ => σ,fun _ _ h => Equiv.ext (congrFun h)⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map f))
    (fun i _ _ => by positivity))
  rw [sum_map]
  apply sum_le_sum
  intro σ _
  rw [norm_units_zsmul,norm_prod]
  exact le_rfl


theorem rescale (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) :
    (∏ i : Fin (m+1), weight i) * |A.det| ≤ ∏ j, ∑ i, weight i * |A i j| := by
  have he := det_ineq (Matrix.of fun i j => weight i*A i j)
  have hw (i : Fin (m+1)) : 0 ≤ weight i := by unfold weight;positivity
  rw [Matrix.det_mul_column weight A,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (prod_nonneg (fun i _ => hw i))] at he
  simpa only [Matrix.of_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw _)] using he

theorem tilt_det (w : Scale m T z) (hh : tilt m + 1 ≤ m/3)
    (v : Fin (m+1) → ℤ) (q : ℕ) :
    |(jet v (q+m) T).det| * exp ((tilt m-T)*cost v) ≤
      14^q * ((∏ j, portion m T (v j)) * ∏ j, share m (v j)) := by
  let A := jet v (q+m) T
  let s (j : Fin (m+1)) := if j = 0 then q else 0
  have he (j : Fin (m+1)) : (∑ i, weight i*|A i j|)*exp ((tilt m-T)*(v j:ℝ)^2) ≤
      weight j * (14^(s j) * (portion m T (v j) * share m (v j))) := by
    have ha : consecutive (m+1) j ≤ m := Nat.le_of_lt_succ (index_lt j)
    have hq : s j = 0 ∨ consecutive (m+1) j = m := by
      by_cases h : j = 0
      · right;simp [h,consecutive]
      left;exact if_neg h
    have hA (i : Fin (m+1)) :
        A i j = B (consecutive (m+1) j+s j) (consecutive (m+1) i) (v j:ℝ) T := by
      cases j using Fin.cases with
      | zero => simp [A,jet,consecutive,s,add_comm]
      | succ k =>
        have e : consecutive (m+1) k.succ = consecutive m k := by unfold consecutive;simp;omega
        simp [A,jet,s,e,index]
    simp only [hA]
    exact column w hh _ ha hq
  have h := prod_le_prod (s := univ) (fun j _ => mul_nonneg
    (sum_nonneg fun i _ => mul_nonneg (show 0 ≤ weight i by unfold weight;positivity)
      (abs_nonneg (A i j))) (exp_pos _).le) (fun j _ => he j)
  rw [prod_mul_distrib,← exp_sum,← mul_sum,prod_mul_distrib,prod_mul_distrib,
    prod_mul_distrib] at h
  have hs : ∏ j, (14:ℝ)^(s j) = 14^q := by simp [s]
  rw [hs] at h
  apply le_of_mul_le_mul_left _ (show 0 < ∏ i : Fin (m+1), weight i by
    apply prod_pos;intro i _;unfold weight;positivity)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (rescale A) (by positivity)).trans h
end
end HeatKernel.FirstFoot.Layer
