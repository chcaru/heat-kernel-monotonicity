/-
A trivalent generating set for the even-sum lattice.
-/
import PolarHeat.EvenSumLattice

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

omit [InnerProductSpace ℝ V] in
theorem nodes (f : Fin 4 → V) :
    even f = Submodule.span ℤ ({f 0+f 2,f 0+f 1,f 0-f 1,f 2+f 3} : Set V) := by
  let A := Submodule.span ℤ ({f 0+f 2,f 0+f 1,f 0-f 1,f 2+f 3} : Set V)
  have hx : f 0 + f 2 ∈ A := Submodule.subset_span (by simp)
  have ha : f 0 + f 1 ∈ A := Submodule.subset_span (by simp)
  have hb : f 0 - f 1 ∈ A := Submodule.subset_span (by simp)
  have hc : f 2 + f 3 ∈ A := Submodule.subset_span (by simp)
  have h : f 0 + f 0 ∈ A := by convert! A.add_mem ha hb using 1; abel
  refine le_antisymm (even_below h ?_) (Submodule.span_le.mpr ?_)
  · intro i
    fin_cases i
    · simp
    · exact hb
    · change f 0 - f 2 ∈ A
      convert! A.sub_mem h hx using 1
      abel
    change f 0 - f 3 ∈ A
    convert! A.sub_mem hx hc using 1
    abel
  simp only [Set.insert_subset_iff,Set.singleton_subset_iff,SetLike.mem_coe]
  exact ⟨ClassicalType.sum_mem f 0 2,ClassicalType.sum_mem f 0 1,
    ClassicalType.diff_mem f 0 1,ClassicalType.sum_mem f 2 3⟩
end FlatBlocks
end
end PolarHeat
