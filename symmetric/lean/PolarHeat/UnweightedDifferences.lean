/-
Isometric differences in a full permutation orbit have a common weight, read from any prescribed edge.
-/
import PolarHeat.ConsecutiveDifferences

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

variable (d : Equiaxial ρ t p) (h : Arrangement R)
    (hd : ∀ i j, i ≠ j → p i-p j ∈ roots R)
include d h hd

theorem permute_edge (k l i j) : mult R (p i-p j) =
    mult R (p (Equiv.swap k l i) - p (Equiv.swap k l j)) := by
  by_cases e : k = l
  · simp [e]
  have hv := h.invariant (hd k l e) (p i-p j)
  rw [map_sub,d.swap e,d.swap e] at hv
  exact hv.symm

theorem weights (hi : i ≠ j) (hk : k ≠ l) : mult R (p i-p j) = mult R (p k-p l) := by
  have hn := (Equiv.swap i k).injective.ne hi
  rw [Equiv.swap_apply_left] at hn
  rw [d.permute_edge h hd i k i j,Equiv.swap_apply_left,
    d.permute_edge h hd (Equiv.swap i k j) l,
    Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hn hk]

theorem edges (hi : i ≠ j) : Steps R ρ t (mult R (p i-p j)) p :=
  ⟨d,fun _ _ => d.weights h hd (by simp [Fin.ext_iff]) hi⟩

end Equiaxial

end
end PolarHeat.Dynkin
