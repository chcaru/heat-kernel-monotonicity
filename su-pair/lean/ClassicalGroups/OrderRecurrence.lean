/-
Second-order relation for the last column as the coefficient order increases.
-/
import ClassicalGroups.CoefficientTail

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem row_one (w : Scale m T z) :
    (↑(m+1:ℕ):ℝ)*row (m+1) m T = 2*T*firstRow m T := by
  rw [row,firstRow,pow_succ,Nat.factorial_succ,Nat.cast_mul]
  have := w.pos
  field_simp

theorem cross_rec (T : ℝ) (j b : ℕ) :
    P (j+2) (b+1) T =
      (1+(↑(j+1:ℕ)-↑(b+1:ℕ))/(2*T))*P (j+1) (b+1) T -
        ↑(j+1:ℕ)/(2*T)*P j (b+1) T := by
  have he : P (j+1) b T = P (j+1) (b+1) T + ↑(j+1:ℕ)/(2*T)*P j b T := by
    rw [symmetric (j+1) (b+1),recurrence b j,symmetric b j,symmetric b (j+1)]
    ring
  rw [recurrence (j+1) b,he,recurrence j b]
  ring

theorem advance (w : Scale m T z) (q : ℕ) :
    ((m:ℝ)+q+2) * row (m+(q+2)) m T =
    (2*T+q+1)*row (m+(q+1)) m T - 2*T*row (m+q) m T := by
  have hm := w.rank
  have ht := w.pos
  have he : P (m+q+2) m T =
      (1+((q:ℝ)+1)/(2*T))*P (m+q+1) m T - ↑(m+q+1:ℕ)/(2*T)*P (m+q) m T := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    change m = b+1 at hb
    have h := cross_rec T (m+q) b
    rw [← hb,show (↑(m+q+1:ℕ):ℝ)-↑m = q+1 by push_cast;ring] at h
    exact h
  rw [← add_assoc,← add_assoc m q 1,row,row,row,he,pow_succ _ (m+q+1),pow_succ _ (m+q),
    Nat.factorial_succ (m+q+1),Nat.factorial_succ (m+q)]
  have ha : (0:ℝ) < ↑m+q+1 := by positivity
  have hb : (0:ℝ) < ↑m+q+2 := by positivity
  push_cast
  rw [show (m:ℝ)+q+1+1 = m+q+2 by ring]
  field_simp
  ring

theorem rate_eq (w : Scale m T z) : rate z^2 = z*rate z-z := by
  have he := w.equation
  rw [show sigma z = 1-rho z by unfold rho;ring] at he
  have hz : 0 < z := by linarith [w.left]
  rw [eq_div_iff hz.ne'] at he
  rw [rate]
  linear_combination -z * he
end
end HeatKernel.FirstFoot.Layer
