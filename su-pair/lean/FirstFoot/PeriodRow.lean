/-
The moving array and the right-hand distances from X_{n-2}.
Indices here are integers, including on the two unbounded tails.
-/
import FirstFoot.ForceTail

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

def gap (X : ℤ → ℝ) := X 1 - X 0
def spanGap (n : ℕ) (X : ℤ → ℝ) := X (n-2) - X 1

/-- One logarithmic zero array, at fixed T. -/
structure OrderedLift (n : ℕ) (T : ℝ) (X : ℤ → ℝ) : Prop where
  strict : StrictMono X
  shift : ∀ i : ℤ, X (i+n) = X i + 2*T

/-- The extra degree bound enters the gap estimates for the first foot. -/
structure PeriodRow (n : ℕ) (T : ℝ) (X : ℤ → ℝ) : Prop extends OrderedLift n T X where
  degree : 4 ≤ n

/-- The two outer gap comparisons (14). -/
structure OuterGaps (X : ℤ → ℝ) : Prop where
  middle : gap X ≤ X (-1) - X (-2)
  last : X (-1) - X (-2) ≤ X 0 - X (-1)

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ}

namespace OrderedLift

theorem shift_mul (hr : OrderedLift n T X) (i : ℤ) (j : ℕ) :
    X (i + j*(n:ℤ)) = X i + j*(2*T) := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    rw [add_mul, one_mul, ← add_assoc, hr.shift, ih]
    ring

theorem shift_sub (hr : OrderedLift n T X) (i : ℤ) :
    X (i - n) = X i - 2*T := by
  have := hr.shift (i-n)
  rw [sub_add_cancel] at this
  linarith

end OrderedLift

namespace PeriodRow

theorem gap_pos (hr : PeriodRow n T X) : 0 < gap X :=
  sub_pos.mpr (hr.strict (by decide : (0:ℤ) < 1))

theorem span_pos (hr : PeriodRow n T X) : 0 < spanGap n X :=
  sub_pos.mpr (hr.strict (by have := hr.degree; omega))

theorem end_one (hr : PeriodRow n T X) : X (n-1) = X (-1) + 2*T := by
  rw [show (n:ℤ)-1 = -1+n by ring, hr.shift]

theorem end_two (hr : PeriodRow n T X) : X (n-2) = X (-2) + 2*T := by
  rw [show (n:ℤ)-2 = -2+n by ring, hr.shift]

theorem period_eq (hr : PeriodRow n T X) :
    2*T = gap X + spanGap n X + (X (-1) - X (-2)) + (X 0 - X (-1)) := by
  rw [gap, spanGap, hr.end_two]
  ring

theorem right_distances (hr : PeriodRow n T X) (hg : OuterGaps X) :
    RightDistances n (2*T) (gap X) (fun i : ℕ => X (n-1+i) - X (n-2)) := by
  refine ⟨hr.degree, hr.gap_pos, ?_, ?_, ?_, ?_⟩
  · linarith only [hr.period_eq, hr.span_pos, hg.middle, hg.last]
  · simp only [Nat.cast_zero, add_zero, hr.end_one, hr.end_two]
    linarith only [hg.middle]
  · rw [Nat.cast_one, sub_add_cancel, show X n = X 0 + 2*T by simpa using hr.shift 0,
      hr.end_two]
    linarith only [hg.middle, hg.last]
  · intro i _
    have h := hr.strict.monotone (show (1:ℤ) + n ≤ n-1+↑(i+2) by omega)
    rw [hr.shift] at h
    rw [hr.end_two]
    linarith only [hg.middle, hg.last, h, show gap X = X 1-X 0 from rfl]

theorem toSites (hr : PeriodRow n T X) (hg : OuterGaps X)
    (hf : ∀ i : ℤ, X i + X (-1-i) ≤ X 0 + X (-1)) :
    Sites n T (fun i : ℕ => X i) := by
  have hn := hr.degree
  refine ⟨hn, fun i _ j _ hij => hr.strict (by omega), by simpa using hr.shift 0, ?_, ?_⟩
  · intro i j hij _
    rw [show (j:ℤ) = -1-i+n by omega, hr.shift, show ((n-1:ℕ):ℤ) = n-1 by omega, hr.end_one,
      Nat.cast_zero]
    linarith only [hf i]
  · rw [show ((n-1:ℕ):ℤ) = n-1 by omega, show ((n-2:ℕ):ℤ) = n-2 by omega,
      hr.end_one, hr.end_two, Nat.cast_one, Nat.cast_zero]
    linarith only [hg.middle, show gap X = X 1-X 0 from rfl]

end PeriodRow

end
end HeatKernel.FirstFoot
