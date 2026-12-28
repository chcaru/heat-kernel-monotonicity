/-
Successive reversed polynomials have comparable positive values. The sharpened ratio controls the edge jets.
-/
import ClassicalGroups.LaguerreRatios

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}


variable {a b : ℕ}

theorem step_bound (w : Range n T) (ha : a ≤ n+3) (hb : b ≤ n+3) :
    0 < P a b T ∧ 0.87 * P a b T ≤ P (a+1) b T ∧ P (a+1) b T ≤ P a b T := by
  suffices ∀ k : ℕ, ∀ a b, a+b ≤ k → a ≤ n+3 → b ≤ n+3 →
      0 < P a b T ∧ 0.87*P a b T ≤ P (a+1) b T ∧ P (a+1) b T ≤ P a b T from
    this _ _ _ le_rfl ha hb
  intro k
  induction k with
  | zero =>
    intro a b h _ _
    rw [show b=0 by omega,constant,constant];norm_num
  | succ k ih =>
    intro a b h ha hb
    cases b with
    | zero => rw [constant,constant];norm_num
    | succ b =>
      obtain ⟨hp,hl,_⟩ := ih b a (by omega) (by omega) ha
      rw [symmetric b a,symmetric _ a] at hl
      rw [symmetric] at hp
      have hr : (↑(b+1:ℕ):ℝ)/(2*T) ≤ 0.11 := by
        have hc : (↑(b+1:ℕ):ℝ) ≤ (n:ℝ)+3 := by exact_mod_cast hb
        rw [div_le_iff₀ (by linarith [w.pos])]
        linarith [w.rank,w.real]
      rw [recurrence]
      have ht := w.pos
      refine ⟨by linarith,?_,sub_le_self _ (by positivity)⟩
      linarith [mul_le_mul_of_nonneg_right hr hp.le]

theorem price (w : Range n T) (ha : a ≤ n+3) (hb : b ≤ n) :
    0.9 * P a b T ≤ P (a+1) b T := by
  cases b with
  | zero => rw [constant,constant];norm_num
  | succ b =>
    obtain ⟨hp,hl,_⟩ := step_bound w (by omega : b ≤ n+3) ha
    rw [symmetric b a,symmetric _ a] at hl
    rw [symmetric] at hp
    have hr : (↑(b+1:ℕ):ℝ)/(2*T) ≤ 1/12 := by
      have hc : (↑(b+1:ℕ):ℝ) ≤ n := by exact_mod_cast hb
      rw [div_le_iff₀ (by linarith [w.pos])]
      linarith [w.rank]
    rw [recurrence]
    linarith [mul_le_mul_of_nonneg_right hr hp.le]

theorem cover (w : Range n T) (ha : a ≤ n+3) (hb : b ≤ n+3) :
    (4/5:ℝ)^b ≤ P a b T := by
  induction b with
  | zero => rw [constant,pow_zero]
  | succ b ih =>
    have hh := ih (by omega)
    have he := (step_bound w (by omega : b ≤ n+3) ha).2.1
    rw [symmetric b a,symmetric _ a] at he
    rw [pow_succ]
    linarith [show (0:ℝ) ≤ (4/5:ℝ)^b by positivity]

theorem pair (w : Range n T) (ha : a < n+3) (hb : b < n+3) :
    P a b T ≤ 2 * P (a+1) (b+1) T := by
  obtain ⟨hp,h,_⟩ := step_bound w ha.le hb.le
  have he := (step_bound w hb.le ha).2.1
  rw [symmetric b (a+1),symmetric (b+1) (a+1)] at he
  linarith
end
end HeatKernel.FirstFoot.EarlyPeak
