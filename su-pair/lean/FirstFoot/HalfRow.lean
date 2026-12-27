/-
A symmetric row represented on the open half period.
-/
import FirstFoot.MatchedPair
import FirstFoot.Reciprocal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Interlace

structure Sym (n : ℕ) (T : ℝ) (X : ℤ → ℝ) : Prop where
  row : OrderedLift n T X
  refl : ∀ i : ℤ, X (-1-i) = -X i

variable {n m j i : ℕ} {T : ℝ} {X Y F G : ℤ → ℝ}

theorem sym (A : Trajectory n) (he : A.flatEnd) (ht : 0 < T) : Sym n T (A.X T) :=
  ⟨A.row _ ht,A.reciprocal he ht⟩

namespace Sym

variable (a : Sym n T X)
include a

theorem reflected (i : ℕ) (hi : i < n) :
    X (↑(n-1-i:ℕ)) = 2*T-X i := by
  rw [show (↑(n-1-i:ℕ):ℤ) = -1-i+n by omega,a.row.shift,a.refl]
  ring

theorem pos (i : ℕ) : 0 < X i := by
  have hh := a.row.strict (show -1-(i:ℤ) < i by omega)
  rw [a.refl] at hh
  linarith only [hh]

theorem below (hi : i < n/2) : X i < T := by
  have hh := a.row.strict (show (i:ℤ) < ↑(n-1-i:ℕ) by omega)
  rw [a.reflected i (by omega)] at hh
  linarith only [hh]

theorem above (hi : i < n) (hh : n/2 ≤ i) : T ≤ X i := by
  have hl := a.row.strict.monotone (show (↑(n-1-i:ℕ):ℤ) ≤ i by omega)
  rw [a.reflected i hi] at hl
  linarith only [hl]

theorem middle (hn : n%2 = 1) : X (↑(n/2:ℕ)) = T := by
  have hh := a.reflected (n/2) (by omega)
  rw [show n-1-n/2=n/2 by omega] at hh
  linarith only [hh]

theorem eqn (ha : ForceLaw X F) (ht : 0 < T) (i : ℕ) :
    ∑ j ∈ range n, wf T (X j-X i) = F i := by
  have hs := residue_sum (ha i) (a.row.degree_pos ht) 0
  rw [zero_add,Nat.Ico_zero_eq_range] at hs
  refine (sum_congr rfl ?_).trans hs
  intro j _
  refine tsum_congr fun k => ?_
  rw [a.row.shift_int]
  congr 1
  ring

end Sym

end Interlace

end
end HeatKernel.FirstFoot
