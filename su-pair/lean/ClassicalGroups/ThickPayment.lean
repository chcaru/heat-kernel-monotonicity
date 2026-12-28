/-
Paying the tensor tilt for every thick column, with a geometric majorant by height.
-/
import ClassicalGroups.Cutoff

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n r : ℕ} {b u t x : ℝ}


theorem choose_bound (hr : 0 < r) (hn : r < n) (hx : (n:ℝ)*x = r)
    (hp : x ∈ Set.Ioo (0:ℝ) 1) :
    (n.choose r:ℝ) ≤ (1/2)*exp ((r:ℝ)*(-log x+1-x/2)) := by
  have hq := sub_pos.mpr hp.2
  have he := bin_peak hr hn hx hp
  let y := r*log x+(((n:ℝ)-r)*log (1-x))
  have hy : exp y = x^r*(1-x)^(n-r) := by
    unfold y
    rw [← Nat.cast_sub hn.le,exp_add,exp_nat_mul,exp_nat_mul,exp_log hp.1,exp_log hq]
  have hh : (n.choose r:ℝ) ≤ (1/2)*exp (-y) := by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),hy,mul_comm]
    exact he
  refine hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
  unfold y
  rw [← hx]
  linarith only [mul_le_mul_of_nonneg_left (entropy_log hp) (Nat.cast_nonneg (α:=ℝ) n)]

def debt (k : Fin n) := if thin (cutoff n) k then (0:ℝ) else (1/4)*(0.82)^hgt k

theorem debt_nn (k : Fin n) : 0 ≤ debt k := by unfold debt;split <;> positivity

theorem debt_small (k : Fin n) : debt k ≤ 1/2 := by
  rw [debt]
  split
  · norm_num
  have he := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 0.82) (by norm_num) (n := hgt k)
  linarith

theorem thick_bound (hn : 49 ≤ n) (k : Fin n) (hk : ¬thin (cutoff n) k) :
    D (col k)^2 * exp ((hgt k:ℝ)-(cutoff n/n)*cost k) ≤ debt k := by
  let r := hgt k
  let x := (r:ℝ)/n
  obtain ⟨hr,hx⟩ := tall_bounds hn k hk
  have hp : 0 < n := Fin.pos k
  have hj : hgt k < n := by unfold hgt;omega
  have he : (n:ℝ)*x = r := mul_div_cancel₀ _ (by positivity)
  have hu : x ∈ Set.Ioo (0:ℝ) 1 := by
    have hr' : 0 < r := by unfold r;omega
    exact ⟨by unfold x;positivity,hx.2.trans_lt (by norm_num)⟩
  have hh := choose_bound (r:=hgt k) (by omega) hj he hu
  rw [col_choose]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh 2)
    (exp_pos _).le).trans ?_
  rw [mul_pow,← exp_nat_mul,mul_assoc,← exp_add,debt,if_neg hk]
  simp only [Nat.cast_ofNat]
  have he' : 2*((hgt k:ℝ)*(-log x+1-x/2))+(hgt k-cutoff n/n*cost k) =
      (hgt k:ℝ)*excessRate (cutoff n) x := by
    rw [price,excessRate]
    change 2*((r:ℝ)*(-log x+1-x/2))+(r-cutoff n/n*(r*(n-r))) = _
    unfold x r
    field_simp;ring
  rw [he',show (1/2:ℝ)^2 = 1/4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le discount _)
  rw [← exp_nat_mul,exp_le_exp]
  exact mul_le_mul_of_nonneg_left (excess_rate (cutoff_bounds hn).1 hx) (by positivity)
end
end HeatKernel.FirstFoot.LateTime
