/-
The two extreme representatives for an arbitrary reflection axis.
-/
import FirstFoot.FlatCenters
import FirstFoot.StrictCenters

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ} {a l r : ℤ}

theorem OrderedLift.center_mod_from (hr : OrderedLift n T X) (a l k : ℤ) :
    pairCenter X a ((k-l)%n+l) = pairCenter X a k := by
  have hp : Function.Periodic (pairCenter X a) (n:ℤ) := hr.center_shift a
  have he := hp.zsmul ((k-l)/n) ((k-l)%n+l)
  rw [zsmul_eq_mul, Int.cast_id,
      show (k-l)%(n:ℤ)+l+(k-l)/n*n = k by
        rw [Int.emod_def,mul_comm ((k-l)/(n:ℤ))]; ring] at he
  exact he.symm

theorem Folded.range (hf : Folded n X a) (hr : OrderedLift n T X) (hn : 0 < n)
    (hl : l = (a+1)/2) (hu : r = (a+n)/2) : CenterRange X a l r := by
  intro k
  have h₀ := Int.emod_nonneg (k-l) (show (n:ℤ) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos (k-l) (show 0 < (n:ℤ) by omega)
  rw [← hr.center_mod_from a l k,← hr.center_min a ((k-l)%n+l)]
  exact ⟨hf.ordered (by omega) (by omega) (by omega),
    hf.ordered (by omega) (by omega) (by omega)⟩

end
end HeatKernel.FirstFoot
