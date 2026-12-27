/-
A locally bounded exponential majorant in the frequency height.
Only the growth on bounded matrix sets matters.
-/
import MatrixHeat.Smooth
import FirstFoot.WeylGaussianBound

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {u : Vec n} {t : ℝ}

def gauge (M : Mat n) := 1 + ∑ i, ∑ j, ‖companion M i j‖

theorem gauge_cont : Continuous (gauge (n := n)) :=
  continuous_const.add (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => (companion_smooth _ _).continuous.norm)

theorem one_le_gauge (M : Mat n) : 1 ≤ gauge M :=
  le_add_of_nonneg_right (by positivity)

theorem entry_le_gauge (M : Mat n) (i j : Fin n) : ‖companion M i j‖ ≤ gauge M := by
  calc
    _ ≤ ∑ k, ‖companion M i k‖ :=
      single_le_sum (f := fun k => ‖companion M i k‖) (fun _ _ => norm_nonneg _) (mem_univ j)
    _ ≤ ∑ l, ∑ k, ‖companion M l k‖ :=
      single_le_sum (f := fun l => ∑ k, ‖companion M l k‖) (fun _ _ => by positivity) (mem_univ i)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

theorem power_le (M : Mat n) (k : ℕ) (i j : Fin n) :
    ‖(companion M ^ k) i j‖ ≤ (gauge M*n)^k := by
  have hg := one_le_gauge M
  induction k generalizing i j with
  | zero =>
    rw [pow_zero,pow_zero,Matrix.one_apply]
    split <;> simp
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    refine le_trans (norm_sum_le _ _) ?_
    calc
      _ ≤ ∑ _ : Fin n, (gauge M*n)^k * gauge M := by
        refine sum_le_sum fun l _ => ?_
        rw [norm_mul]
        exact mul_le_mul (ih _ _) (entry_le_gauge M l j) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]; ring

theorem chi_bound (hn : 0 < n) (m : Fin n → ℤ) (M : Mat n)
    {B : ℝ} (hb : gauge M*n ≤ B) :
    ‖chi hn m M‖ ≤ (n.factorial:ℝ) * B^(2*Weyl.height m*n) := by
  have hg : 1 ≤ gauge M * n := one_le_mul_of_one_le_of_one_le (one_le_gauge M)
    (by exact_mod_cast hn)
  rw [chi,Matrix.det_apply']
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), ∏ _ : Fin n, B^(2*Weyl.height m) := by
      refine sum_le_sum fun p _ => ?_
      rw [norm_mul,Complex.norm_intCast,abs_unit_intCast,one_mul,norm_prod]
      refine prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ?_
      exact (power_le M (exponentAt m _) (lastNode hn) _).trans
        ((pow_le_pow_left₀ (zero_le_one.trans hg) hb _).trans
          (pow_le_pow_right₀ (hg.trans hb) (exponent_le m _)))
    _ = _ := by simp [pow_mul,Fintype.card_perm]

def costLoss (n : ℕ) (h : ℤ) (a b B : ℝ) :=
  2 * ((n:ℝ)*B)^2/a + b * |(h:ℝ)^2/n + rhoSq n|

theorem weighted_growth (hn : 0 < n) (m : Fin n → ℤ) {a b B : ℝ}
    (ha : 0 < a) (he : a ≤ t) (hl : t ≤ b) (hb : 0 ≤ B) :
    B^(2 * Weyl.height m * n) * exp (-t * casimir m) ≤
      exp (costLoss n (∑ i, m i) a b B) * exp (-(a/2) * casimir m) := by
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hb (show B ≤ exp B by linarith [Real.add_one_le_exp B]) _)
    (exp_pos _).le) ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  let c := ((∑ i, m i:ℤ):ℝ)^2/n + rhoSq n
  have hc : (t - a/2)*c ≤ b * |c| :=
    le_trans (mul_le_mul_of_nonneg_left (le_abs_self c) (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c))
  have hs : 0 ≤ 2*((n:ℝ)*B)^2/a + a/2*(Weyl.height m:ℝ)^2 - 2*n*B*(Weyl.height m:ℝ) := by
    rw [show 2*((n:ℝ)*B)^2/a + a/2*(Weyl.height m:ℝ)^2 - 2*n*B*(Weyl.height m:ℝ) =
        (a*Weyl.height m-2*(n:ℝ)*B)^2/(2*a) by field_simp; ring]
    positivity
  have hh := height_sq hn m
  rw [show casimir m = squares m - c by unfold casimir c; ring]
  unfold costLoss
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  change _ ≤ 2*((n:ℝ)*B)^2/a + b * |c| + _
  linarith [mul_le_mul_of_nonneg_left hh ha.le,
    mul_nonneg (sub_nonneg.mpr he) ((sq_nonneg _).trans hh)]

end
end HeatKernel.FirstFoot.MatrixHeat
