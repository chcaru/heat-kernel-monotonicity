/-
Evaluation of the periodic force on one period of an ordered row.
-/
import FirstFoot.CoolImages

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

structure Row (n : ℕ) (T : ℝ) (X F : ℤ → ℝ) : Prop extends OrderedLift n T X where
  time : 0 < T
  law : ForceLaw X F

namespace Row

variable {n : ℕ} {T : ℝ} {X F : ℤ → ℝ} (h : Row n T X F)
include h

theorem pos : 0 < n := h.degree_pos h.time

theorem arranged (i : ℤ) : ∑ j ∈ range n, wrapped T force (X j-X i) = F i := by
  have e := residue_sum (h.law i) h.pos 0
  rw [zero_add,Nat.Ico_zero_eq_range] at e
  refine (sum_congr rfl ?_).trans e
  intro j _
  refine tsum_congr fun k => ?_
  rw [h.shift_int]
  congr 1
  ring

theorem series (i j : ℤ) : Summable (images T (X j-X i)) := by
  have hn : (n:ℤ) ≠ 0 := by have := h.pos; omega
  have he : Function.Injective (fun k : ℤ => j+k*n) :=
    fun _ _ hxy => mul_right_cancel₀ hn (add_left_cancel hxy)
  refine ((h.law i).summable.comp_injective he).congr fun k => ?_
  simp only [images,Function.comp_apply,h.shift_int]
  congr 1
  ring

theorem distance {i j : ℤ} (ha : i < j) (hb : j < i+n) :
    0 < X j-X i ∧ X j-X i < 2*T := by
  have he := h.strict hb
  rw [h.shift] at he
  exact ⟨sub_pos.mpr (h.strict ha), by linarith⟩

end Row

def diff (X Y : ℤ → ℝ) (i : ℤ) := X i-Y i

variable {n : ℕ} {T : ℝ} {X Y F G : ℤ → ℝ}

theorem forward (h : Row n T X F) (k : Row n T Y G)
    {i j : ℤ} (ha : i < j) (hb : j < i+n) (he : diff X Y j ≤ diff X Y i) :
    2*stiffness T*(diff X Y i-diff X Y j) ≤
      wrapped T force (X j-X i)-wrapped T force (Y j-Y i) := by
  unfold diff at he ⊢
  rw [show X i-Y i-(X j-Y j) = (Y j-Y i)-(X j-X i) by ring]
  exact wrapped_difference (h.distance ha hb).1 (k.distance ha hb).2 (by linarith)
    (h.series i j) (k.series i j)

theorem force_gap (h : Row n T X F) (k : Row n T Y G)
    {i j : ℕ} (hi : i ∈ range n) (hj : j ∈ range n) (he : diff X Y j ≤ diff X Y i) :
    2*stiffness T*(diff X Y i-diff X Y j) ≤
      wrapped T force (X j-X i)-wrapped T force (Y j-Y i) := by
  rw [mem_range] at hi hj
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact forward h k (by omega) (by omega) he
  · simp
  have hd : diff X Y (j+n : ℤ) = diff X Y j := by
    rw [diff,diff,h.shift,k.shift]
    ring
  have hp := forward h k (i := i) (j := (j:ℤ)+n) (by omega) (by omega) (by rwa [hd])
  rw [hd,h.shift,k.shift,add_sub_right_comm,add_sub_right_comm (Y j),
    wrapped_shift,wrapped_shift] at hp
  exact hp

end Cooling

end
end HeatKernel.FirstFoot
