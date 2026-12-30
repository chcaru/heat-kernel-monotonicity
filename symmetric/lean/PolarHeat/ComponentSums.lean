/-
Modulo periods a word in a connected component is its coordinate sum at the anchor.
-/
import PolarHeat.EdgeComponents

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

namespace Flips

variable [Fintype ι]

def component (R : ι → Factor V) (L : Submodule ℤ V) (i : ι) : Finset ι := by
  classical
  exact univ.filter (Together R L i)

@[simp] theorem component_iff : j ∈ component R L i ↔ Together R L i j := by
  classical
  simp [component]

theorem component_self (R : ι → Factor V) (L : Submodule ℤ V) (i : ι) :
    i ∈ component R L i := component_iff.mpr (Together.self R L i)

theorem component_eq (h : Together R L i j) : component R L i = component R L j := by
  ext k
  rw [component_iff,component_iff]
  exact ⟨h.symm.trans,h.trans⟩

theorem component_coset (p : Periods R L Q) (hi : isolated R i) (n : ι → ℤ) :
    (∑ j ∈ component R L i, n j • axis R j) -
      (∑ j ∈ component R L i, n j) • axis R i ∈ L := by
  rw [sum_smul,← sum_sub_distrib]
  refine L.sum_mem fun j hj => ?_
  rw [← smul_sub]
  have ht := component_iff.mp hj
  exact L.smul_mem _ (by simpa using L.neg_mem (ht.component p hi).2.2.2)

end Flips
end
end PolarHeat.Deck
