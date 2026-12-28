/-
Involutions, their two orthogonal projections, and the first variations.
-/
import ClassicalGroups.Stationary

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

theorem inv_same (hp : P * P = 1) : star (rep P) = rep P := by
  rw [← rep_inv,← eq_inv_of_mul_eq_one_left hp]

theorem project_formula (hp : P * P = 1) : rep P = 2 • B P - 1 := by
  rw [B,blockOp,inv_same hp]
  simp only [two_smul]
  module

omit [FiniteDimensional ℂ E] in
theorem rep_square (hp : P * P = 1) : rep P * rep P = 1 := by rw [← rep_mul,hp,rep_one]

theorem project_mul (hp : P * P = 1) : B P * rep P = B P := by
  rw [B,blockOp,inv_same hp,smul_mul_assoc,add_mul,add_mul,rep_square hp]
  simp only [two_smul,add_mul,one_mul]
  module

theorem project_idem (hp : P * P = 1) : B P * B P = B P := by
  have h := project_mul hp
  rw [project_formula hp,two_smul,mul_sub,mul_add,mul_one] at h
  exact smul_right_injective (M := Op E) (show (2:ℂ) ≠ 0 by norm_num) (by
    simp only [two_smul]
    exact sub_eq_iff_eq_add.mp h)

theorem project_pow (hp : P * P = 1) (k : ℕ) : B P ^ (k+1) = B P := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,ih,project_idem hp]

theorem project_wave (hp : P * P = 1) (k : ℕ) : wave P (k+1) = B P := by
  rw [wave,project_pow hp,project_mul hp]

theorem trace_anti {A : Op E} (ha : T.dual A = A) (hx : X ∈ T.lie) : tr (A * X) = 0 := by
  have h := T.tr_dual (A * X)
  rw [T.dual_mul,ha,Anti.skew_dual hx,neg_mul,map_neg,tr_mul X] at h
  linear_combination -h / 2

theorem first_zero (hp : P * P = 1) (hx : X ∈ T.lie) (k : ℕ) :
    along hx (fun Q => moment Q (k+1)) P = 0 := by
  have h : T.dual (wave P k) = wave P k := by
    cases k with
    | zero => simp [wave,inv_same hp]
    | succ n => rw [project_wave hp,B_dual]
  rw [first_moment P hx,trace_anti h hx,Complex.zero_re,mul_zero]
end Polar
end
end HeatKernel.ClassicalGroups
