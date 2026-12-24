/-
The real multiplier determines the sum in one labeled period.
-/
import FirstFoot.ZeroEnergy

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {X : ℤ → ℝ} {n : ℕ} {T : ℝ}

def trace (n : ℕ) (X : ℤ → ℝ) := ∑ i ∈ range n, X i

theorem shift_trace (hr : OrderedLift n T X) (k : ℤ) :
    trace n (fun i => X (i+k)) = trace n X + 2*T*k := by
  have he (j : ℤ) : trace n (fun i => X (i+(j+1))) =
      trace n (fun i => X (i+j)) + 2*T := by
    let f := fun i : ℕ => X (i+j)
    have hh := sum_range_sub f n
    simp only [f,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,sum_sub_distrib,
      show (n:ℤ)+j = j+n by ring,hr.shift] at hh
    unfold trace
    simp only [show ∀ i : ℕ, (i:ℤ)+(j+1) = (i:ℤ)+1+j by intro i; ring]
    linarith only [hh]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [he,ih,Int.cast_add,Int.cast_one]
    ring
  | pred k ih =>
    have hh := he (-(k:ℤ)-1)
    rw [sub_add_cancel,ih] at hh
    rw [Int.cast_sub,Int.cast_one]
    linarith

theorem flip_log (x : ℝ) : log (1+exp x) - log (1+exp (-x)) = x := by
  rw [← log_div (by positivity) (by positivity),exp_neg,
    show (1+exp x)/(1+(exp x)⁻¹) = exp x by field_simp; ring,log_exp]

theorem energy_shift (hr : OrderedLift n T X) (hx : Tails X) :
    energy X (2*T)-energy X 0 = 2*n*T - (trace n X+2*T) := by
  have he := (summable_log_one_add_of_summable (hx (2*T))).hasSum.sub
    ((Equiv.subRight (n:ℤ)).hasSum_iff.mpr (summable_log_one_add_of_summable (hx 0)).hasSum)
  have hw := hasSum_sum (s := range n)
    (f := fun (k : ℕ) (i : ℤ) => if i = (k:ℤ)+1 then 2*T-X ((k:ℤ)+1) else 0)
    (a := fun (k : ℕ) => 2*T-X ((k:ℤ)+1)) (fun k _ => hasSum_ite_eq _ _)
  have hh : (∑ k ∈ range n, (2*T-X ((k:ℕ)+1))) = 2*n*T - (trace n X+2*T) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have hs := shift_trace hr 1
    simp only [Int.cast_one,mul_one] at hs
    unfold trace at hs ⊢
    rw [hs]
    ring
  rw [hh] at hw
  apply he.unique
  refine hw.congr_fun fun i => ?_
  simp only [Function.comp_apply,Equiv.subRight_apply,odds,hr.shift_sub,sub_zero,zero_sub]
  by_cases hi : 0 < i ∧ i ≤ n
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, i = (k:ℤ)+1 := ⟨(i-1).toNat,by omega⟩
    rw [if_neg (by omega),if_pos (by omega),
      show X i-2*T = -(2*T-X i) by ring,flip_log,sum_eq_single k]
    · rw [if_pos hk,hk]
    · exact fun l _ hl => if_neg (by omega)
    · exact fun h => False.elim (by rw [mem_range] at h; omega)
  rw [sum_eq_zero (fun k hk => if_neg (by rw [mem_range] at hk; omega))]
  split_ifs <;> first | omega | ring_nf

end ThetaRows

end
end HeatKernel.FirstFoot
