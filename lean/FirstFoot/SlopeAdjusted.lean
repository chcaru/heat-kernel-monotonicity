/-
The Gaussian-corrected scores are periodic and their oscillation contracts exponentially.
-/
import FirstFoot.SlopeRatio

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {t y : ℝ} {i j : ℤ}

def step (n : ℕ) (t : ℝ) := 2*t/n

def adjusted (m : ℕ) (t y : ℝ) (k : ℤ) :=
  level m t y k + step (m+1) t*(k+y)

theorem step_pos {n : ℕ} (hn : 0 < n) (ht : 0 < t) : 0 < step n t := by
  unfold step
  positivity

theorem step_eq {n : ℕ} (hn : 0 < n) (t : ℝ) : n * step n t = 2*t :=
  mul_div_cancel₀ _ (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0)

theorem adjusted_period (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    Function.Periodic (adjusted m t y) (↑(m+1:ℕ):ℤ) := by
  intro k
  rw [adjusted,adjusted,level_period hm ht hy hu,Int.cast_add,Int.cast_natCast]
  linarith only [step_eq (Nat.succ_pos m) t]

theorem increment (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (hij : i ≤ j) :
    adjusted m t y j - adjusted m t y i ≤
      (j-i:ℝ)*step (m+1) t*factor (m+1) t := by
  rcases hij.eq_or_lt with rfl|h
  · simp
  have he := level_bound hm ht hy hu h
  change (j-i:ℝ)*(step (m+1) t*(1-factor (m+1) t)) ≤ _ at he
  unfold adjusted
  linarith only [he]

theorem oscillation (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (i j : ℤ) :
    adjusted m t y j - adjusted m t y i ≤
      (m:ℝ)*step (m+1) t*factor (m+1) t := by
  let d := (j-i) % (↑(m+1:ℕ):ℤ)
  have hd := mem_Ico.mp (mod_mem (k := j-i) (Nat.succ_pos m))
  have hd0 : 0 ≤ d := hd.1
  have hd1 : d ≤ m := by have : d < ↑(m+1:ℕ) := hd.2; omega
  have hp : adjusted m t y (i+d) = adjusted m t y j := by
    have he := (adjusted_period hm ht hy hu).sub_zsmul_eq (x := j) ((j-i)/↑(m+1:ℕ))
    convert he using 2
    rw [zsmul_eq_mul,Int.cast_id]
    unfold d
    rw [Int.emod_def]
    ring
  rw [← hp]
  refine (increment hm ht hy hu (by omega : i ≤ i+d)).trans ?_
  have h' : ((i+d:ℤ):ℝ)-i ≤ m := by rw [Int.cast_add,add_sub_cancel_left]; exact_mod_cast hd1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h'
    (step_pos (Nat.succ_pos _) ht).le) (exp_pos _).le

end SlopeLimit

end
end HeatKernel.FirstFoot
