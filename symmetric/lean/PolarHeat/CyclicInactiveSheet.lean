/-
In every rank in the full type A case an inactive sheet fails uniqueness.
-/
import PolarHeat.CyclicCriticalSheets

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

variable [FiniteDimensional ℝ V] [DiscreteTopology (weights e)]

theorem Frame.inactive_tie (h : Frame r e) (hij : i ≠ j) :
    let q := triangle e i j
    ∃ z ∈ weights e, ‖q‖ < ‖q-z‖ ∧ InCell (coroots e) (q-z) ∧ ¬Single (coroots e) (q-z) := by
  intro q
  have he : 1 < ((univ.erase i).erase j).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    have := h.rank
    omega
  obtain ⟨k,hk,u,hu,hku⟩ := one_lt_card.mp he
  simp only [mem_erase,mem_univ,and_true] at hk hu
  let z := e i + e j + e k
  have hz : z ∈ weights e :=
    (weights e).add_mem ((weights e).add_mem (weight _ _) (weight _ _)) (weight _ _)
  have hn := h.third_tie hij hk.2 hk.1 hu.2 hu.1 hku.symm
  refine ⟨z,hz,?_,h.third_cell hij hk.2 hk.1,hn⟩
  by_contra! he'
  apply hn
  apply (h.active_single hij ⟨hz,?_⟩).2
  intro y hy
  exact he'.trans (by simpa using (h.weight_triple hij).center.2 _ hy)

end
end PolarHeat.TypeA
