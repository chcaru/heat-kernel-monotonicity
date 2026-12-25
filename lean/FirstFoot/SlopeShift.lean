/-
Every zero moves by a common positive minimum when the turn increases.
-/
import FirstFoot.SlopeOrder

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {m : ℕ} {X Z : Jets.Path (m+1)} {t y z : ℝ}

def factor (n : ℕ) (t : ℝ) := exp (-2*Cooling.q n*(Cooling.ct t-1))

def driftRate (n : ℕ) (t : ℝ) := 2*t/n*(1-factor n t)

theorem factor_lt {n : ℕ} (hn : 0 < n) (ht : 0 < t) : factor n t < 1 :=
  (damped n ht).resolve_right hn.ne'

theorem rate_pos {n : ℕ} (hn : 0 < n) (ht : 0 < t) : 0 < driftRate n t :=
  mul_pos (by positivity) (sub_pos.mpr (factor_lt hn ht))

def endRow (m : ℕ) (y : ℝ) (i : ℤ) : ℝ := if i = m then 1+2*y else 1

theorem realizes (hm : 0 < m) (h : Product X m 1 m y) (hy : 0 < y) (hu : y < 1) :
    ∃ A : Trajectory (m+1), A.X = X.X ∧ Cooling.End A (endRow m y) := by
  obtain ⟨Y,hY⟩ := Mixed.common_exists hm
  have hA : Products X y (bank m m y 1) (Mixed.upper m y) := by
    simpa only [Nat.cast_one,one_mul,Mixed.upper] using! h.rays (τ := m+1) (.inl rfl)
  refine ⟨(Wronskians.upper hm hA hY).coupled.trajectory (by norm_num),rfl,?_⟩
  intro i hi
  exact Terminal.terminal h hy hu i (by omega) (by have := mem_range.mp hi; omega)

theorem row_mean (m : ℕ) (y z : ℝ) :
    Cooling.mean (m+1) (endRow m y) (endRow m z) = (2*(y-z))/(m+1) := by
  rw [Cooling.mean,sum_range_succ]
  rw [sum_eq_zero (s := range m) (fun i hi => show Cooling.diff (endRow m y) (endRow m z) i = 0 by
    have hn : (i:ℤ) ≠ m := by exact_mod_cast (mem_range.mp hi).ne
    simp [Cooling.diff,endRow,hn])]
  simp only [Cooling.diff,endRow,if_true,zero_add,Nat.cast_succ]
  ring

theorem shift (hm : 0 < m) (ht : 0 < t)
    (h : Product X m 1 m y) (k : Product Z m 1 m z) (hy : 0 < y) (hu : z < 1)
    (hz : y ≤ z) (i : ℤ) :
    X.X t i + driftRate (m+1) t*(z-y) ≤ Z.X t i := by
  obtain ⟨A,hA,ha⟩ := realizes hm h hy (hz.trans_lt hu)
  obtain ⟨B,hB,hb⟩ := realizes hm k (hy.trans_le hz) hu
  have he := entry ha hb ht (fun j _ => by unfold endRow; split <;> linarith) i
  rw [hA,hB,row_mean,div_le_iff₀ ht] at he
  unfold driftRate factor
  rw [Nat.cast_succ]
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

end SlopeLimit

end
end HeatKernel.FirstFoot
