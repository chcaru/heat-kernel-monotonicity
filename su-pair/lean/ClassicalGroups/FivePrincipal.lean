/-
Positivity and monotonicity of the reversed Laguerre factor.
-/
import ClassicalGroups.FiveRemainder

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.EarlyPeak.Narrow
noncomputable section

open Wronskians ShortTime
open Lattice (Fiber)

variable {m n q r : ℕ} {T t : ℝ} {z : ℂ}

variable {a b : ℕ}

theorem step_bound (w : Span n T) (ha : a ≤ n) (hb : b ≤ n) :
    0 < P a b T ∧ 0.87 * P a b T ≤ P (a+1) b T ∧ P (a+1) b T ≤ P a b T := by
  suffices ∀ k : ℕ, ∀ a b, a+b ≤ k → a ≤ n → b ≤ n →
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
        have hc : (↑(b+1:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast hb
        rw [div_le_iff₀ (by linarith [w.pos])]
        linarith [w.rank,w.real]
      rw [recurrence]
      have ht := w.pos
      refine ⟨by linarith,?_,sub_le_self _ (by positivity)⟩
      linarith [mul_le_mul_of_nonneg_right hr hp.le]

theorem cover (w : Span n T) (ha : a ≤ n) (hb : b ≤ n) :
    (4/5:ℝ)^b ≤ P a b T := by
  induction b with
  | zero => rw [constant,pow_zero]
  | succ b ih =>
    have hh := ih (by omega)
    have he := (step_bound w (by omega : b ≤ n) ha).2.1
    rw [symmetric b a,symmetric _ a] at he
    rw [pow_succ]
    linarith [show (0:ℝ) ≤ (4/5:ℝ)^b by positivity]

theorem principal_bounds (w : Span n T) :
    HasDerivAt (principal n) (deriv (principal n) T) T ∧
    0 ≤ T*deriv (principal n) T ∧ 0.04 ≤ principal n T := by
  have hn := w.degree
  have hc := w.cap
  have h := cover w (a:=n) (b:=n-1) le_rfl (by omega)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    exact (P_deriv (k+1) k w.pos).differentiableAt.hasDerivAt
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
    have hh := (step_bound w (a:=k+1) (b:=k) (by omega) (by omega)).1
    have ht := w.pos
    refine mul_nonneg ht.le ?_
    change 0 ≤ deriv (P (k+1+1) (k+1)) T
    rw [(P_deriv (k+1) k ht).deriv]
    exact mul_nonneg (by positivity) hh.le
  refine le_trans ?_ h
  rcases show n = 14 ∨ n = 15 by omega with rfl|rfl <;> norm_num
end
end HeatKernel.FirstFoot.EarlyPeak.Narrow
