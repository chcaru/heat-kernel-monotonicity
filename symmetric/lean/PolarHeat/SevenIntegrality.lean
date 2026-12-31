/-
Pairings of simple axes with all 56 weights are integral. Every weight differs from the highest weight by an integral root combination.
-/
import PolarHeat.SevenWalk

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

variable (g : Diagram 1 a)
include g

lemma node_integral (hx : x ∈ nodes a) (i : Fin 7) : ∃ b : ℤ, ⟪a i,x⟫ = b := by
  suffices ∀ j, ∃ b : ℤ, ⟪a j,x⟫ = b from this i
  refine node_induction g (P := fun y => ∀ j, ∃ b : ℤ, ⟪a j,y⟫ = b) ?_ ?_ hx
  · intro j
    rw [base,(g.frame checked7 orbits7).pair]
    exact ⟨if j = E7.first then 1 else 0, by simp⟩
  intro y _ h j k
  obtain ⟨v,hv⟩ := h j
  obtain ⟨u,hu⟩ := h k
  exact ⟨u-v*cartan k j,by rw [reflection,div_one,inner_sub_right,real_inner_smul_right,
    hv,hu,g.gram,one_mul,Int.cast_sub,Int.cast_mul]⟩

lemma node_diff (hx : x ∈ nodes a) : x - base a ∈ lattice a := by
  refine node_induction g (P := fun y => y - base a ∈ lattice a) ?_ ?_ hx
  · simp
  intro y hy h i
  obtain ⟨b,hb⟩ := node_integral g hy i
  rw [reflection,div_one,hb,sub_right_comm,Int.cast_smul_eq_zsmul ℝ]
  exact (lattice a).sub_mem h ((lattice a).smul_mem _ (Submodule.subset_span (Set.mem_range_self _)))

omit g in
lemma twice_base (a : Fin 7 → V) : base a + base a ∈ lattice a := by
  rw [base_eq,label,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  exact combine_mem _ _

end
end PolarHeat.Seven
