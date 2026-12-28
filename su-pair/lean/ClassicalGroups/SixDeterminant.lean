/-
Bound permutation terms using the sum of the row and column orders.
-/
import ClassicalGroups.SixRadius

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

open EdgeJets
variable {h : ℕ} {z : ℂ}

def cj (v : Fin (m+1) → ℤ) (q : ℕ) (z : ℂ) :=
  Matrix.of fun i j => B (if j = 0 then q else index m j)
    (Wronskians.consecutive (m+1) i) (v j:ℂ) z

theorem det_real (v : Fin (m+1) → ℤ) (q : ℕ) (T : ℝ) :
    ((jet v q T).det:ℂ) = (cj v q T).det := by
  refine (RingHom.map_det Complex.ofRealHom (jet v q T)).trans ?_
  congr 1
  ext i j : 1
  simp [jet,cj,B]

theorem permutation_entry (v : Fin (m+1) → ℤ) (σ : Equiv.Perm (Fin (m+1)))
    (hq : q ≤ m+h) (hm : (m:ℝ) ≤ T) (hz : ‖z‖ ≤ T) :
    ‖∏ i, cj v q z (σ i) i‖ ≤ 7^(m*(m+1)/2) * 6^h * exp (T/3*cost v) := by
  rw [norm_prod]
  have he (i : Fin (m+1)) :
      ‖cj v q z (σ i) i‖ ≤ (7/6:ℝ)^(σ i).rev.val * 6^(height h i.rev) *
        exp (T/3*(v i:ℝ)^2) := by
    simp only [cj,Matrix.of_apply,index_rev,step_eq]
    have hi : ((σ i).rev.val:ℝ) ≤ T :=
      (by exact_mod_cast (show (σ i).rev.val ≤ m by omega) : ((σ i).rev.val:ℝ) ≤ m).trans hm
    refine (column_entry (v i) hi hz).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (by split <;> omega)) (by positivity)) (by positivity)
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => he i)).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
    Equiv.sum_comp σ (fun i : Fin (m+1) => i.rev.val),
    show ∑ i : Fin (m+1), i.rev.val = m*(m+1)/2 from
      (Equiv.sum_comp Fin.revPerm (fun i : Fin (m+1) => i.val)).trans (sum_indices _),
    show ∑ i : Fin (m+1), height h i.rev = m*(m+1)/2+h from
      (Equiv.sum_comp Fin.revPerm (fun i : Fin (m+1) => height h i)).trans (sum_height _ _),
    cost,mul_sum,exp_sum,pow_add,← mul_assoc,← mul_pow]
  norm_num

theorem det_estimate (v : Fin (m+1) → ℤ) (hq : q ≤ m+h) (hm : (m:ℝ) ≤ T) (hz : ‖z‖ ≤ T) :
    ‖(cj v q z).det‖ ≤ (m+1).factorial * (7:ℝ)^(m*(m+1)/2) * 6^h * exp (T/3*cost v) := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have he (σ : Equiv.Perm (Fin (m+1))) :
      ‖((Equiv.Perm.sign σ:ℤ):ℂ) * ∏ i, cj v q z (σ i) i‖ ≤
        7^(m*(m+1)/2)*6^h*exp (T/3*cost v) := by
    rw [norm_mul,Complex.norm_intCast]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e <;>
      simpa [e] using permutation_entry v σ hq hm hz
  refine (sum_le_sum (fun σ _ => he σ)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  ring
end
end HeatKernel.FirstFoot.CentralCheck
