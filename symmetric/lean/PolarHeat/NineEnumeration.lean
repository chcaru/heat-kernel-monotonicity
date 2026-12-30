/-
Equivalence of the actual restricted root labels with the signed list, preserving every weight.
-/
import PolarHeat.NineMultiplicity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff

variable {i j : Fin 9} (h : Data (n := 2) r 2 0 1 f R L)

include h

theorem Data.nine_equiv (hs : Simple R) :
    ∃ e : Fin 9 ≃ ι, ∀ i, (nine r f i = (R (e i)).a ∨ nine r f i = -(R (e i)).a) ∧
      (R (e i)).m = (nineM i:ℝ) := by
  choose e he using h.nine_index hs
  refine ⟨Equiv.ofBijective e ⟨?_,?_⟩,he⟩
  · intro i j hh
    have hk := (he i).1
    rw [hh] at hk
    apply h.nine_distinct
    rcases hk with hv|hv <;> rcases (he j).1 with hw|hw <;> simp [hv,hw]
  intro i
  have ht : mass R (atom (R i).a) = (R i).m := hs.singleton (LinearIsometryEquiv.refl ℝ V) i
  rw [h.nine_sum _ (atom_even _)] at ht
  by_contra hn
  have ha : ∀ j, atom (R i).a (nine r f j) = 0 := by
    intro j
    unfold atom
    rw [if_neg]
    intro hu
    apply hn
    refine ⟨j,(hs.distinct _ _ ?_).symm⟩
    rcases hu with hu|hu <;> rcases (he j).1 with hw|hw <;> simp [hu,hw]
  simp only [ha,mul_zero,sum_const_zero] at ht
  exact (hs.positive i).ne ht

end
end PolarHeat.ClassicalType
