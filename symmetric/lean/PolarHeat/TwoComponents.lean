/-
In the absence of a flat part the shortest outside word has support on at least two distinct root components.
-/
import PolarHeat.EqualRadiusPairs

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

namespace Coupling
variable (hz : Outside L (singlesAndPairs R L) z)
include hz

theorem active : ∃ i, touched R z i := by
  by_contra! h
  exact hz.away (single_mem hz.mem (Or.inl fun i => not_not.mp (h i)))

open Submodule

theorem outside [FiniteDimensional ℝ V] (hf : curved R = ⊤) (i : ι) :
    ∃ j, touched R z j ∧ ¬linked R i j := by
  by_contra! h
  let B := block R i
  have hm : z - B.starProjection z ∈ (curved R)ᗮ := by
    refine euclidean.mem ?_
    intro j
    by_cases he : linked R i j
    · exact sub_starProjection_mem_orthogonal (K:=B) z _ he.mem
    have hg : ¬ touched R z j := fun hg => he (h j hg)
    rw [inner_sub_right,show ⟪(R j).a,z⟫ = 0 from not_not.mp hg,
      inner_eq_zero_symm.mp (block_orthogonal he (B.starProjection_apply_mem z)
        (linked.refl R j).mem),sub_zero]
  rw [hf] at hm
  have he := inner_self_eq_zero.mp (hm _ (show z - B.starProjection z ∈
      (⊤ : Submodule ℝ V) from trivial))
  rw [sub_eq_zero,eq_comm,starProjection_eq_self_iff] at he
  exact hz.away (single_mem hz.mem (Or.inr ⟨i,he⟩))

theorem short_coset (p : CentralForm R L) : InCell (corootSpan R) z :=
  cell_iff.mpr fun _ hw => hz.bound (compact_sub p (Submodule.mem_sup_left hw))

end Coupling
end
end PolarHeat.Deck
