/-
Quantitative ratio estimate for the entire square of indices, including the last two diagonals.
-/
import ClassicalGroups.LayerStep

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem start (w : Scale m T z) (ha : a ≤ m) :
    1 ≤ allowance m z (2*m-a) := by
  have := w.rank
  have hg := w.gap_pos
  have hn : (a:ℝ) ≤ m := by exact_mod_cast ha
  rw [allowance,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left
    (show gap z^2 ≤ gap z by nlinarith [w.gap_lt]) (Nat.cast_nonneg (α:=ℝ) m)]

theorem ratio (w : Scale m T z) (ha : a ≤ m) (hb : b ≤ m) :
    0 < P a b T ∧ rho z * P a b T ≤ P (a+1) b T ∧
    P (a+1) b T ≤ (rho z + allowance m z (2*m-a-b)) * P a b T := by
  suffices ∀ k a b : ℕ, a+b ≤ k → a ≤ m → b ≤ m →
      0 < P a b T ∧ rho z * P a b T ≤ P (a+1) b T ∧
      P (a+1) b T ≤ (rho z + allowance m z (2*m-a-b)) * P a b T from
    this _ a b le_rfl ha hb
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b h ha hb
    cases b with
    | zero =>
      rw [constant,constant,mul_one,mul_one,Nat.cast_zero,sub_zero]
      exact ⟨one_pos,w.rho_bounds.2.le,by linarith [w.rho_pos,start w ha]⟩
    | succ b =>
      obtain ⟨hp,hl,hu⟩ := ih (a+b) (by omega) b a (by omega) (by omega) ha
      rw [symmetric b a,symmetric _ a] at hl hu
      rw [symmetric] at hp
      rw [recurrence]
      have hh : (a:ℝ) ≤ m := by exact_mod_cast ha
      apply estimate_step w hb (by linarith) hp hl
      rwa [show (2*(m:ℝ)-a-↑(b+1:ℕ)+1) = 2*m-b-a by push_cast;ring]

theorem ratio_half (w : Scale m T z) (ha : a ≤ m) (hb : b ≤ m) :
    P a b T ≤ 2*P (a+1) b T := by
  obtain ⟨hp,hl,_⟩ := ratio w ha hb
  nlinarith [w.rho_bounds.1]

theorem tiny (w : Scale m T z) (h : x ≤ 1) :
    allowance m z x ≤ 2/(m*gap z^2) := by
  have := w.gap_pos
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [w.gap_lt]
end
end HeatKernel.FirstFoot.Layer
