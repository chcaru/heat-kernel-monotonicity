/-
Reversed Laguerre polynomials. Recursion, symmetry and differentiation without root enclosures.
-/
import ClassicalGroups.RelativeCost

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


def p (a b : ℕ) (x : ℝ) :=
  ∑ i ∈ range (b+1), (a.choose i:ℝ) * b.descFactorial i * x^i
def u (T : ℝ) := 1/(-2*T)
def P (a b : ℕ) (T : ℝ) := p a b (u T)

theorem ext_p (a b l : ℕ) (h : b ≤ l) (x : ℝ) :
    p a b x = ∑ i ∈ range (l+1), (a.choose i:ℝ)*b.descFactorial i*x^i :=
  sum_subset (range_mono (by omega : b+1 ≤ l+1)) fun i _ hi => by
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr (show b < i by simp at hi;omega)]

theorem symmetric (a b : ℕ) (T : ℝ) : P a b T = P b a T := by
  rw [P,P,ext_p a b (max a b) (le_max_right ..),ext_p b a _ (le_max_left a b)]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

theorem constant (a : ℕ) (T : ℝ) : P a 0 T = 1 := by simp [P,p]

theorem recurrence (a b : ℕ) (T : ℝ) :
    P (a+1) (b+1) T = P a (b+1) T - ↑(b+1:ℕ)/(2*T) * P a b T := by
  simp only [P,p,sum_range_succ' (n := b+1),Nat.descFactorial_zero,Nat.choose_zero_right,
    Nat.succ_descFactorial_succ,Nat.choose_succ_succ,mul_sum]
  rw [add_sub_right_comm,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Nat.cast_add,Nat.cast_mul,pow_succ,u]
  ring

theorem p_deriv (a b : ℕ) (x : ℝ) :
    HasDerivAt (p (a+1) (b+1)) (↑(a+1:ℕ)*↑(b+1:ℕ)*p a b x) x := by
  have he : p (a+1) (b+1) = fun y =>
      (∑ i ∈ range (b+1), (↑((a+1).choose (i+1)):ℝ) *
        ↑((b+1).descFactorial (i+1)) * y^(i+1)) + 1 := by
    ext y; rw [p,sum_range_succ']; simp
  rw [he,p,mul_sum]
  refine (HasDerivAt.fun_sum (x:=x) (u:=range (b+1)) (A := fun i y =>
    (↑((a+1).choose (i+1)):ℝ) * ↑((b+1).descFactorial (i+1)) * y^(i+1)) (A' := fun i => (↑(a+1:ℕ):ℝ)*↑(b+1:ℕ)*
    ((a.choose i:ℝ)*b.descFactorial i*x^i)) ?_).add_const 1
  intro i _
  refine (((hasDerivAt_id' x).pow (i+1)).const_mul _).congr_deriv ?_
  rw [Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.add_sub_cancel]
  have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.add_one_mul_choose_eq a i)
  simp only [Nat.cast_mul] at h
  linarith only [congrArg (fun y : ℝ => y * ↑(b+1:ℕ) * b.descFactorial i * x^i) h]

theorem P_deriv (a b : ℕ) (ht : 0 < T) : HasDerivAt (P (a+1) (b+1))
    (↑(a+1:ℕ)*↑(b+1:ℕ)/(2*T^2)*P a b T) T := by
  have hd : HasDerivAt u (1/(2*T^2)) T := by
    refine ((hasDerivAt_const T 1).div ((hasDerivAt_id' T).const_mul (-2))
      (by dsimp;linarith)).congr_deriv ?_
    field_simp;ring
  exact ((p_deriv a b _).comp T hd).congr_deriv (by rw [P];ring)
end
end HeatKernel.FirstFoot.EarlyPeak
