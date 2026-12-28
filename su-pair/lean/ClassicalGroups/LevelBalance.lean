/-
The adjacent-level balance, with all boundary weights and collisions checked.
-/
import ClassicalGroups.BoxSteps

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}



variable {d : ℕ} {i : Fin n}
theorem move_up (h : InLevel d m) (hs : upPay m i ≠ 0) : InLevel (d+1) (step m i) := by
  have hm := (nonsingular (step m i)).mp (right_ne_zero_of_mul (left_ne_zero_of_mul hs))
  refine ⟨fun j k hjk => ?_,fun j => ?_,?_⟩
  · have hn := hm.ne hjk.ne
    have he := h.1 hjk
    unfold step at *
    split_ifs at * <;> omega
  · have hj : 0 ≤ m j := h.2.1 j
    change 0 ≤ step m i j
    unfold step;split <;> omega
  rw [step_sum,h.2.2];omega

theorem move_down (h : InLevel (d+1) (step m i)) (hs : upPay m i ≠ 0) : InLevel d m := by
  have hm := (nonsingular m).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hs))
  refine ⟨fun j k hjk => ?_,fun j => ?_,?_⟩
  · have hn := hm.ne hjk.ne
    have he := h.1 hjk
    unfold step at he
    split_ifs at he <;> omega
  · have hj : 0 ≤ step m i j := h.2.1 j
    change 0 ≤ m j
    by_cases e : j = i
    · subst j
      have hh : Moves.scalar m i + 1 ≠ 0 := right_ne_zero_of_mul hs
      have he : m i + 1 ≠ 0 := by exact_mod_cast (show (m i:ℝ)+1 ≠ 0 from hh)
      simp [step] at hj;omega
    simpa [step,e] using hj
  have hh := h.2.2
  rw [step_sum] at hh;omega

def gate (d : ℕ) (f : (Fin n → ℤ) → ℝ) (m : Fin n → ℤ) :=
  by classical exact if InLevel d m then f m else 0

theorem sum_gate (d : ℕ) (f : (Fin n → ℤ) → ℝ) : Summable (gate d f) := by
  refine summable_of_ne_finset_zero (s := (finite_support n d).toFinset) fun m hm => ?_
  simp only [Set.Finite.mem_toFinset,Set.mem_setOf_eq] at hm
  exact if_neg hm

theorem new_old (d : ℕ) (i : Fin n) :
    ∑' m, gate d (fun x => upPay x i) m = ∑' m, gate (d+1) (fun x => downPay x i) m := by
  conv_rhs => rw [← (boost i).tsum_eq]
  refine tsum_congr fun m => ?_
  change _ = gate (d+1) (fun x => downPay x i) (step m i)
  unfold gate
  simp only [equal_pay]
  by_cases h : upPay m i = 0
  · simp [h]
  split_ifs with h1 h2 h3
  · rfl
  · exact (h2 (move_up h1 h)).elim
  · exact (h1 (move_down h3 h)).elim
  · rfl


def W (n d : ℕ) := ∑' m : Fin n → ℤ, gate d (fun x => size x ^ 2) m

theorem weight_zero (n : ℕ) : W n 0 = 1 := by
  rw [W,tsum_eq_single (base n)]
  · simp [gate,base_level,base_size]
  intro m hm
  exact if_neg (fun e => hm (level_zero e))

theorem induct (n d : ℕ) : ((n:ℝ)^2+d)*W n d = ((d:ℝ)+1)*W n (d+1) := by
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun i _ => new_old d (i:Fin n))
  rw [← Summable.tsum_finsetSum (fun i _ => sum_gate d (fun x => upPay x i)),
      ← Summable.tsum_finsetSum (fun i _ => sum_gate (d+1) (fun x => downPay x i))] at hh
  rw [W,W,← tsum_mul_left,← tsum_mul_left]
  refine Eq.trans ?_ (hh.trans ?_)
  · refine tsum_congr fun m => ?_
    by_cases h : InLevel d m
    · simp [gate,h,mass_up h]
    simp [gate,h]
  refine tsum_congr fun m => ?_
  by_cases h : InLevel (d+1) m
  · simp [gate,h,mass_down h]
  simp [gate,h]
end
end HeatKernel.FirstFoot.LateTime
