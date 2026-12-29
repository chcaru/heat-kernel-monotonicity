/-
The rank one chamber, with arbitrary scale.
-/
import PolarHeat.Chain
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Algebra.BigOperators.Fin

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def lineChamber (x : V) (hx : x ≠ 0) : Chamber (Submodule.span ℤ ({x} : Set V)) := by
  let r := ‖x‖ ^ 2 / 2
  have hp : 0 < r := half_pos (pow_pos (norm_pos_iff.mpr hx) 2)
  have he : ‖x‖ ^ 2 = 2 * r := (mul_div_cancel₀ _ two_ne_zero).symm
  have hi : ∀ u ∈ ({x} : Set V), ∀ v ∈ ({x} : Set V), Multiple r ⟪u,v⟫ := by
    simp only [Set.mem_singleton_iff, forall_eq, real_inner_self_eq_norm_sq]
    exact ⟨2, by simpa using he⟩
  let f : Fin (0+1) → V := ![x]
  have hf : Frame f := by
    refine ⟨fun i => ?_, fun i j e => (e (by omega)).elim⟩
    fin_cases i
    exact he.symm ▸ (show 0 < 2 * r by positivity)
  let L := Submodule.span ℤ ({x} : Set V)
  have hx' : x ∈ L := Submodule.subset_span (by simp)
  refine hf.simplex hp he (min_even hp (by simpa using he) hi) ?_ ?_ ?_ ?_ (fun i => Fin.elim0 i)
  · simpa [f, he] using (show r / (2 * r) ≤ 1 by rw [div_le_iff₀ (by positivity)]; linarith)
  · apply space_support
    rintro y (rfl : y = x)
    exact space_mem f 0
  · exact ⟨Or.inr ⟨rfl,L.neg_mem hx'⟩, reflect_root (c := -1) (by norm_num) hp
      (by change -x = (-1 : ℝ) • x; simp) hx' he hi⟩
  · exact ⟨Or.inl rfl, reflect_root (c := 1) one_ne_zero hp
      (by change x = (1 : ℝ) • x; simp) hx' he hi⟩
end
end PolarHeat
