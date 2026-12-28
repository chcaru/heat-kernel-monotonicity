/-
Identify every Taylor coefficient before using a Cauchy bound at a moving radius.
-/
import ClassicalGroups.GeneratingFunction

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

def diag (j : ℕ) (T : ℝ) := (2*T)^j * P j j T

theorem factorial_ell (j : ℕ) (T : ℝ) : (j.factorial:ℝ)*ell j T = diag j T := by
  rw [ell,row,diag]
  field_simp

theorem diag_first (ht : 0 < T) : diag 1 T = 2*T-1 := by
  rw [diag,pow_one,recurrence 0 0,symmetric 0 1,constant,constant]
  norm_num
  field_simp

theorem diag_step (ht : 0 < T) (j : ℕ) :
    diag (j+2) T =
      (2*T - 2*↑(j+1:ℕ)-1)*diag (j+1) T - (↑(j+1:ℕ):ℝ)^2*diag j T := by
  have h : P (j+2) (j+2) T = P (j+1) (j+1) T -
      ↑(j+1:ℕ)/(2*T)*P j (j+1) T - ↑(j+2:ℕ)/(2*T)*P (j+1) (j+1) T := by
    rw [recurrence (j+1) (j+1),symmetric (j+1) (j+2),recurrence (j+1) j,
      symmetric (j+1) j]
  have he : P j (j+1) T = P (j+1) (j+1) T + ↑(j+1:ℕ)/(2*T)*P j j T := by
    rw [recurrence j j];ring
  rw [diag,diag,diag,h,he,pow_succ _ (j+1),pow_succ _ j]
  push_cast
  field_simp
  ring

theorem gen_deriv (ht : 0 < T) (m : ℕ) :
    iteratedDeriv m (gen T) 0 = ↑(diag m T) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [diag,constant,gen]
    | 1 => rw [gen_first,diag_first ht];push_cast;rfl
    | j+2 =>
      rw [gen_step,ih (j+1) (by omega),ih j (by omega),diag_step ht]
      push_cast
      rfl
end
end HeatKernel.FirstFoot.Layer
