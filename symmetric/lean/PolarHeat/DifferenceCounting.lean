/-
A difference root occurs in exactly two ordered slots when signs are identified.
-/
import PolarHeat.DifferenceReflections
import PolarHeat.AxialRoots

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Equiaxial
variable (h : Equiaxial ρ t p)
include h

theorem atom_diff (hne : i ≠ j) (k l) : atom (p i - p j) (p k - p l) =
    (if i = k then if j = l then 1 else 0 else 0) +
    (if j = k then if i = l then 1 else 0 else 0) := by
  have ff : p i - p j = p k - p l ↔ i = k ∧ j = l :=
    ⟨h.identify hne,by rintro ⟨rfl,rfl⟩;rfl⟩
  have gg : p i - p j = -(p k - p l) ↔ i = l ∧ j = k := by
    rw [neg_sub]
    exact ⟨h.identify hne,by rintro ⟨rfl,rfl⟩;rfl⟩
  unfold atom
  simp only [ff,gg]
  by_cases e : i = k
  · subst k
    simp [hne.symm]
  by_cases e' : j = k
  · subst k
    simp [hne]
  simp [e,e']

theorem counted (hne : i ≠ j) : ∑ k, ∑ l, atom (p i - p j) (p k - p l) = 2 := by
  simp only [h.atom_diff hne,sum_add_distrib,← ite_sum_zero,sum_ite_eq,Finset.mem_univ,if_true]
  norm_num

end Equiaxial

end
end PolarHeat.Dynkin
