/-
An arbitrary orthogonal sum in the usual lattice coordinates, including the zero-dimensional case.
-/
import PolarHeat.FlatStandardBlock
import PolarHeat.RefineMetricList

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

def StandardSum (L : Submodule ℤ V) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (T : κ → Submodule ℤ V),
    (∀ i, Standard (T i)) ∧
    (∀ i j, i ≠ j → ∀ u ∈ T i, ∀ v ∈ T j, ⟪u,v⟫ = 0) ∧ L = ⨆ i, T i

theorem sum : FlatList L ↔ StandardSum L := by
  constructor
  · intro h
    obtain ⟨κ,k,T,p⟩ := family h
    refine ⟨κ,k,T,fun i => standard.mp (p.block i),p.orth,le_antisymm ?_ (iSup_le p.le)⟩
    intro x hx
    obtain ⟨u,hu,rfl⟩ := p.integral _ hx
    exact Submodule.sum_mem_iSup hu
  rintro ⟨κ,k,T,b,h,rfl⟩
  simpa only [Set.mem_univ,iSup_true] using FlatList.assemble (S:=T) (Set.finite_univ)
    (fun i _ => (standard.mpr (b i)).list) (fun i _ j _ => h i j)
end FlatBlocks
end
end PolarHeat
