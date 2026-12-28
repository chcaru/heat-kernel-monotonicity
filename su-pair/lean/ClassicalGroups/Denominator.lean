/-
Keep the integer multiplier of each of the three determinants explicit.
-/
import ClassicalGroups.AtomWeight

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

def facDen : ℕ → ℕ
  | 0 => 1
  | i+1 => facDen i * den i

def weight (m h : ℕ) := facDen m * den (m+h)

theorem facDen_eq (m : ℕ) : facDen m = ∏ i ∈ range m, den i := by
  induction m with
  | zero => simp [facDen]
  | succ m ih => rw [facDen,ih,prod_range_succ]

theorem weight_eq (m h : ℕ) : ∏ j : Fin (m+1), den (height h j) = weight m h := by
  rw [weight,facDen_eq,Fin.prod_univ_castSucc,← Fin.prod_univ_eq_prod_range]
  congr 1
  · exact prod_congr rfl fun i _ => by simp [height,last,i.isLt.ne]
  simp [height,last]

theorem weight_pos {h : ℕ} (hH : m+h ≤ 16) : 0 < weight m h := by
  rw [← weight_eq]
  exact prod_pos fun i _ => den_pos ((height_le i).trans hH)

def cap (m h : ℕ) := 6^(m*(m+1)/2) * (weight m h * 5^(m*(m+1)/2+h) * 8^(m+1))

theorem weight_cap {h : ℕ} (hH : m+h ≤ 16) (v : Spin m) (σ : Equiv.Perm (Fin (m+1))) :
    ∑ l : Choice m, |(factor h v σ l:ℝ)| ≤ cap m h := by
  simp only [factor,Int.cast_prod,abs_prod]
  rw [← Fintype.prod_sum (fun i : Fin (m+1) => fun j : Fin 17 =>
    |(atom (height h i) (σ i).val (site v i) j.val:ℝ)|)]
  refine (prod_le_prod (fun i _ => by positivity) fun i _ =>
    weight_entry (v i) ((height_le i).trans hH) (σ i).val).trans_eq ?_
  simp only [prod_mul_distrib,prod_pow_eq_pow_sum,← Nat.cast_prod,
    weight_eq,sum_height,prod_const,card_univ,Fintype.card_fin]
  rw [show ∑ x, (σ x).val = m*(m+1)/2 from
    (Equiv.sum_comp σ (fun i : Fin (m+1) => i.val)).trans (sum_indices _)]
  simp [cap]
end
end HeatKernel.FirstFoot.CentralCheck
