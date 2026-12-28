/-
Summing all tall-column multiplicities and both choices of orientation.
-/
import ClassicalGroups.ThickPayment

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


def wallCost (i : ℕ) := if 6 ≤ i then (1/4:ℝ)*0.82^i else 0

theorem wall_nn (i : ℕ) : 0 ≤ wallCost i := by unfold wallCost;split <;> positivity

theorem wall_sum : HasSum wallCost ((1/4:ℝ)*0.82^6*(1-0.82)⁻¹) := by
  rw [← hasSum_nat_add_iff' 6,sum_eq_zero (f := wallCost) (fun i hi => if_neg (not_le.mpr (mem_range.mp hi))),
    sub_zero]
  refine ((hasSum_geometric_of_lt_one (r:=(0.82:ℝ)) (by norm_num) (by norm_num)).mul_left
    _).congr_fun fun k => ?_
  rw [wallCost,if_pos (by omega),pow_add];ring

theorem wall_budget {f : Fin n → ℕ} (hf : Function.Injective f) :
    ∑ i, wallCost (f i) ≤ 1/2 := by
  rw [← sum_image hf.injOn]
  apply (wall_sum.summable.sum_le_tsum _ (fun i _ => wall_nn i)).trans
  rw [wall_sum.tsum_eq]
  norm_num

theorem debt_budget (hn : 49 ≤ n) : ∑ k : Fin n, debt k ≤ 1 := by
  have hh (k : Fin n) : debt k ≤ wallCost k.val + wallCost (n-k.val) := by
    rw [debt]
    split
    · exact add_nonneg (wall_nn _) (wall_nn _)
    next hk =>
      have ht := (tall_bounds hn k hk).1
      rw [show (1/4:ℝ)*0.82^hgt k = wallCost (hgt k) by rw [wallCost,if_pos ht],hgt,min_def]
      split
      · exact le_add_of_nonneg_right (wall_nn _)
      exact le_add_of_nonneg_left (wall_nn _)
  have h := sum_le_sum (s := univ) fun k _ => hh k
  rw [sum_add_distrib] at h
  have ha := wall_budget (f := fun k : Fin n => k.val) Fin.val_injective
  have hb := wall_budget (f := fun k : Fin n => n-k.val) (by intro i j hij;ext;dsimp at hij;omega)
  linarith only [h,ha,hb]

def multipleDebt (g : Counts n) := ∏ k, debt k ^ g k

theorem multipleDebt_nn (g : Counts n) : 0 ≤ multipleDebt g :=
  prod_nonneg fun k _ => pow_nonneg (debt_nn k) _

theorem cross_nonnegative {I J : Type} {f : I → ℝ} {g : J → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hx : 0 ≤ f) (hy : 0 ≤ g) :
    HasSum (fun p : I × J => f p.1 * g p.2) (a*b) :=
  hf.mul hg (hf.summable.mul_of_nonneg hg.summable hx hy)

set_option maxHeartbeats 140000 in
theorem series_all (p : Fin n → ℝ) (h : ∀ i, p i ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun g : Counts n => ∏ i, p i ^ g i) (∏ i, (1-p i)⁻¹) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := hasSum_geometric_of_lt_one (h 0).1 (h 0).2
    have ht := ih (fun i => p i.succ) (fun _ => h _)
    rw [← (Fin.consEquiv (n := n) (fun _ => ℕ)).hasSum_iff,Fin.prod_univ_succ]
    have hg : (0:ℕ → ℝ) ≤ fun k : ℕ => p 0 ^ k :=
      fun k => pow_nonneg (h 0).1 k
    have hj : (0:Counts n → ℝ) ≤ fun g : Counts n => ∏ i, p i.succ ^ g i := by
      intro g;exact prod_nonneg fun i _ => pow_nonneg (h i.succ).1 (g i)
    have hh := cross_nonnegative he ht hg hj
    refine hh.congr_fun fun v => ?_
    simp [Fin.prod_univ_succ,Fin.consEquiv]


theorem multipleDebt_sum (n : ℕ) :
    HasSum (multipleDebt (n:=n)) (∏ i : Fin n, (1-debt i)⁻¹) :=
  series_all debt fun k => ⟨debt_nn k,(debt_small k).trans_lt (by norm_num)⟩

theorem total_limit (hn : 49 ≤ n) : (∏ i : Fin n, (1-debt i)⁻¹) ≤ exp 2 := by
  have h (i : Fin n) : (1-debt i)⁻¹ ≤ exp (2*debt i) := by
    simpa using inverse_bound (debt_nn i) (debt_small i) 1
  refine le_trans (prod_le_prod (fun i _ => inv_nonneg.mpr
    (sub_nonneg.mpr ((debt_small i).trans (by norm_num)))) (fun i _ => h i)) ?_
  rw [← exp_sum,← mul_sum,exp_le_exp]
  linarith only [debt_budget hn]
end
end HeatKernel.FirstFoot.LateTime
