/-
Rotate the two coordinate planes. The even-sum lattice becomes the full dual grid at double squared scale.
-/
import PolarHeat.SpinCompanion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Four

variable {b : Fin 4 → V} {T : V ≃ₗᵢ[ℝ] V} {u v w A B C D : V}


def blocks (b : Fin 4 → V) := ![b 0+b 1,b 0-b 1,b 2+b 3,b 2-b 3]

lemma grid_eq (b : Fin 4 → V) : even b = half (blocks b) := by
  let W := half (blocks b)
  have h0 : b 0 + b 1 ∈ W := cube_le _ (unit_mem (blocks b) 0)
  have h1 : b 0 - b 1 ∈ W := cube_le _ (unit_mem (blocks b) 1)
  have h2 : b 2 + b 3 ∈ W := cube_le _ (unit_mem (blocks b) 2)
  have h3 : b 2 - b 3 ∈ W := cube_le _ (unit_mem (blocks b) 3)
  have ht : halfSum (blocks b) = b 0 + b 2 := by
    rw [halfSum,Fin.sum_univ_four]
    change (1/2:ℝ) • ((b 0+b 1)+(b 0-b 1)+(b 2+b 3)+(b 2-b 3)) = _
    module
  have hm : b 0 + b 2 ∈ W := by
    rw [← ht]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  have he : b 0 + b 0 ∈ W := by convert! W.add_mem h0 h1 using 1;abel
  refine le_antisymm (even_below he ?_)
    (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  · intro i
    fin_cases i
    · simp
    · exact h1
    · convert! W.sub_mem he hm using 1
      change b 0 - b 2 = _
      abel
    · convert! W.sub_mem hm h2 using 1
      change b 0 - b 3 = _
      abel
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact sum_mem b 0 1
    · exact diff_mem b 0 1
    · exact sum_mem b 2 3
    · exact diff_mem b 2 3
  change halfSum (blocks b) ∈ even b
  rw [ht];exact sum_mem b 0 2

lemma space_blocks (hs : space b = ⊤) : space (blocks b) = ⊤ := by
  let W := space (blocks b)
  have ha : b 0+b 1 ∈ W := space_mem _ 0
  have hb : b 0-b 1 ∈ W := space_mem _ 1
  have hc : b 2+b 3 ∈ W := space_mem _ 2
  have hd : b 2-b 3 ∈ W := space_mem _ 3
  apply top_unique
  rw [← hs]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · convert! W.smul_mem (1/2:ℝ) (W.add_mem ha hb) using 1
    change b 0 = _
    module
  · convert! W.smul_mem (1/2:ℝ) (W.sub_mem ha hb) using 1
    change b 1 = _
    module
  · convert! W.smul_mem (1/2:ℝ) (W.add_mem hc hd) using 1
    change b 2 = _
    module
  · convert! W.smul_mem (1/2:ℝ) (W.sub_mem hc hd) using 1
    change b 3 = _
    module
end
end PolarHeat.ClassicalType
