/-
Difference reflections transport all weights within each signed group.
-/
import PolarHeat.ConsecutiveDifferences
import PolarHeat.SignedData

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Steps
open Signed
variable {M : ℝ} (d : Steps R ρ 0 M p) (h : System R) (hm : 0 < M)
include d h hm

theorem constant (t : ℝ) (i j) : mult R (t • p i) = mult R (t • p j) := by
  by_cases e : i = j
  · rw [e]
  have hv := h.invariant (d.difference h hm e) (t • p i)
  rw [map_smul,d.swap e,Equiv.swap_apply_left] at hv
  exact hv.symm

theorem permute (k l i j) : mult R (p i+p j) =
    mult R (p (Equiv.swap k l i) + p (Equiv.swap k l j)) := by
  by_cases e : k = l
  · simp [e]
  have hv := h.invariant (d.difference h hm e) (p i+p j)
  rw [map_add,d.swap e,d.swap e] at hv
  exact hv.symm

theorem sums (hi : i ≠ j) (hk : k ≠ l) : mult R (p i+p j) = mult R (p k+p l) := by
  have hn := (Equiv.swap i k).injective.ne hi
  rw [Equiv.swap_apply_left] at hn
  rw [d.permute h hm i k i j,Equiv.swap_apply_left,d.permute h hm (Equiv.swap i k j) l,
    Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hn hk]

theorem data (hs : space p = ⊤) (hc : ∀ x ∈ roots R, Form p x)
    (hi : i ≠ j) (he : mult R (p i+p j) = M) :
    Data R ρ (mult R (p i)) (mult R ((2:ℝ) • p i)) M p := by
  refine ⟨d.toEquiaxial,hs,?_,fun a => d.constant h hm 2 a i,fun _ _ => d.all h hm,?_,hc⟩
  · intro a
    simpa using d.constant h hm 1 a i
  exact fun _ _ hk => (d.sums h hm hk hi).trans he

theorem from_axis (hs : space p = ⊤) (hc : ∀ x ∈ roots R, Form p x)
    (hi : i ≠ j) (ht : t ≠ 0) (ha : t • p i ∈ roots R) :
    Data R ρ (mult R (p i)) (mult R ((2:ℝ) • p i)) M p := by
  refine d.data h hm hs hc hi ?_
  have hv := h.invariant ha (p j-p i)
  rw [map_sub,d.axis ht,d.axis ht,if_neg hi.symm,if_pos rfl,sub_neg_eq_add,add_comm] at hv
  exact hv.trans (d.all h hm hi.symm)

end Steps

end
end PolarHeat.Dynkin
