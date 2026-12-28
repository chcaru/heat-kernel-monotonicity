/-
The open column with complex edge parameter in fixed degree.
-/
import ClassicalGroups.OptimalLayer

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def splitJet (v : Fin (m+1) → ℤ) (T : ℝ) (s : ℂ) :=
  Matrix.of fun i j : Fin (m+1) =>
    if j = 0 then ((v 0:ℂ)+s)^consecutive (m+1) i *
      Complex.exp ((-2*(T:ℂ)*v 0)*s)
    else B (index m j) (consecutive (m+1) i) (v j:ℂ) T

def weight (T : ℝ) (v : Slice m) (s : ℂ) :=
  Complex.exp ((T:ℂ)*(1-(cost v.val:ℂ))) * (splitJet v.val T s).det

theorem weight_diff (T : ℝ) (v : Slice m) : Differentiable ℂ (weight T v) := by
  unfold weight
  simp only [Matrix.det_apply',splitJet,Matrix.of_apply]
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.const_mul
  apply Differentiable.fun_finsetProd
  intro j _
  by_cases h : j = 0 <;> simp only [h,if_true,if_false] <;> fun_prop

theorem polynomial_bound (h : ‖s‖ ≤ 2/5) (k : ℤ) (W : Window n (T/2)) :
    ∑ i : Fin n, ‖((k:ℂ)+s)^consecutive n i‖ ≤ exp ((n:ℝ)+T/16*(k:ℝ)^2) := by
  have hk : ‖(k:ℂ)+s‖ ≤ exp ((k:ℝ)^2) := by
    refine (norm_add_le _ _).trans ?_
    linarith [norm_square k,add_one_le_exp ((k:ℝ)^2)]
  refine le_trans (sum_le_card_nsmul _ _ (exp (T/16*(k:ℝ)^2)) ?_) ?_
  · intro i _
    rw [norm_pow]
    refine (pow_le_pow_left₀ (by positivity) hk _).trans ?_
    rw [← exp_nat_mul,exp_le_exp]
    have hi : (consecutive n i:ℝ) ≤ n := by exact_mod_cast (index_lt i).le
    exact mul_le_mul_of_nonneg_right (by linarith [W.rank,Nat.cast_nonneg (α:=ℝ) n])
      (sq_nonneg _)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp n]) (by positivity)


theorem distinguished {v : Fin (m+1) → ℤ} (hc : 3 ≤ cost v) :
    2*‖(v 0:ℂ)‖ ≤ cost v := by
  have hu : ‖(v 0:ℂ)‖ = (|v 0|:ℤ) := by
    rw [Int.cast_abs,← Real.norm_eq_abs]
    simp
  rw [hu]
  rcases le_or_gt |v 0| 1 with hl|hl
  · have : ((|v 0|:ℤ):ℝ) ≤ 1 := by exact_mod_cast hl
    linarith
  have hp : (2:ℝ) ≤ ((|v 0|:ℤ):ℝ) := by exact_mod_cast (show 2 ≤ |v 0| by omega)
  have hi : (v 0:ℝ)^2 ≤ cost v := single_le_sum
    (f := fun i => (v i:ℝ)^2) (fun i _ => sq_nonneg _) (mem_univ _)
  rw [Int.cast_abs] at hp ⊢
  nlinarith [sq_abs (v 0:ℝ)]

theorem exponential_bound {v : Fin (m+1) → ℤ} (hc : 3 ≤ cost v)
    (h : ‖s‖ ≤ 2/5) (ht : 0 < T) :
    ‖Complex.exp ((-2*(T:ℂ)*v 0)*s)‖ ≤ exp (2*T/5*cost v) := by
  rw [Complex.norm_exp,exp_le_exp]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (distinguished hc) ht.le]
end
end HeatKernel.FirstFoot.Cold
