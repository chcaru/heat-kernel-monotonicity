/-
Consecutive bounds after normalization by the speed and the value of the kernel.
-/
import ClassicalGroups.SineJets

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}


def A (m : ℕ) (T : ℝ) (q : ℕ) :=
  q.factorial * adjust m q * core m T (m+q) / core m T (m+1)

theorem adjust_pos (m q : ℕ) : 0 < adjust m q := by unfold adjust; positivity

theorem A_first (w : Range (m+1) T) : A m T 1 = 1 := by
  have h : adjust m 1 = 1 := by
    rw [adjust,pow_one,Nat.factorial_succ,Nat.cast_mul,mul_comm,div_self (by positivity)]
  rw [A,h,Nat.factorial_one,Nat.cast_one,one_mul,one_mul,div_self (core_pos w
    (by decide) (by decide)).ne']

theorem A_pos (w : Range (m+1) T) (hq : 0 < q) (he : q ≤ 4) : 0 < A m T q :=
  div_pos (mul_pos (mul_pos (by positivity) (adjust_pos _ _)) (core_pos w hq he))
    (core_pos w (by decide) (by decide))

theorem A_range (w : Range (m+1) T) (hq : 0 < q) (he : q ≤ 3) :
    0.89 * (q+1:ℝ)*↑(m+1:ℕ)*A m T q ≤ (↑(m+1:ℕ)+(q:ℝ))*A m T (q+1) ∧
    (↑(m+1:ℕ)+(q:ℝ))*A m T (q+1) ≤ 1.001 * (q+1:ℝ)*↑(m+1:ℕ)*A m T q := by
  let c := (q+1:ℝ)*↑(m+1:ℕ)*(q.factorial:ℝ)*adjust m q / core m T (m+1)
  have hc : 0 ≤ c := by
    have := adjust_pos m q
    have := core_pos w (by decide : 0 < 1) (by decide)
    unfold c;positivity
  have ha : (↑(m+1:ℕ)+(q:ℝ))*A m T (q+1) = c * core m T (m+(q+1)) := by
    rw [A,Nat.factorial_succ,adjust_succ]
    unfold c
    push_cast
    rw [show (m:ℝ)+1+q=m+q+1 by ring]
    field_simp
  rw [ha,A]
  obtain ⟨hl,hu⟩ := core_ratio w hq he
  have e1 := mul_le_mul_of_nonneg_left hl hc
  have e2 := mul_le_mul_of_nonneg_left hu hc
  unfold c at *
  simp only [div_eq_mul_inv] at e1 e2 ⊢
  constructor <;> linarith only [e1,e2]
end
end HeatKernel.FirstFoot.EarlyPeak
