/-
Discrete comparison with the affine profile yields the sharp length-dependent center inequality.
-/
import PolarHeat.DiagramArms

open Finset
namespace PolarHeat.Dynkin
noncomputable section

variable {A : Type} [Fintype A]

namespace Graph
variable (G : Graph A) {a b c d e : A}

variable {G}

variable {n m i j : ℕ} {p r : ℕ → A}
namespace Arm
variable (h : G.Arm a b n p)
include h

theorem linear (k i : ℕ) (he : i+1+k = n) :
    (G.w (p i) (p (i+1)) * G.d (p i)) * ((k:ℝ)+1) < ((k:ℝ)+2) * G.d (p (i+1)) := by
  induction k generalizing i with
  | zero =>
    have t := (h.step i (by omega)).flip.lt
    rw [G.sym] at t
    simpa using t
  | succ k ih =>
    have hk := ih (i+1) (by omega)
    have hp : p i ≠ p (i+1+1) := by
      have hh := (h.strict (i+1) (by omega) (by omega)).trans_le (h.drop i (by omega))
      exact fun e => hh.ne (congrArg G.d e.symm)
    have ht := (h.step i (by omega)).flip.lt₂ (h.step (i+1) (by omega)) hp
    rw [G.sym (p (i+1)) (p i)] at ht
    rw [h.unit (i+1) (by omega) (by omega)] at ht hk
    rw [Nat.cast_succ]
    linarith [mul_lt_mul_of_pos_right ht (show 0 < (k:ℝ)+2 by positivity)]

theorem adjacent : G.Adj a b := by simpa [h.start,h.first] using h.step 0 h.length

theorem slope : G.w a b * G.d a * n < ((n:ℝ)+1) * G.d b := by
  have hn := h.length
  obtain _|k := n
  · omega
  have hl := h.linear k 0 (by omega)
  rw [Nat.zero_add,h.start,h.first] at hl
  rw [Nat.cast_succ]
  linarith

theorem cost : G.w a b ^ 2 * n / ((n:ℝ)+1) * G.d a < G.w a b * G.d b := by
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  have hl := mul_lt_mul_of_pos_left h.slope (show 0 < G.w a b from h.adjacent)
  linarith

end Arm

end Graph

end
end PolarHeat.Dynkin
