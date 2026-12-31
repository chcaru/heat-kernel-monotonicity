/-
Expand each flat entry in a listed product into individual circle, triangular or checkerboard factors.
-/
import PolarHeat.NestedMetricFactors
import PolarHeat.AtomicTorus
import PolarHeat.ManifoldList
import PolarHeat.FlatAssembly

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

variable {ι : Type} [Fintype ι] {X : Type} [MetricSpace X]
    {Y : ι → Type} [∀ i, MetricSpace (Y i)]

open Riemann

theorem Single.listed (h : Single X) : FlatPiece X := by
  obtain ⟨E,a,b,c,L,d,i,h,e⟩ := h
  exact ⟨E,a,b,c,L,d,i,h.list,e⟩

def Entry (X : Type) [MetricSpace X] := Single X ∨ Round.Joint X ∨ TableFactor X

theorem refine_list (h : Listed X) : Factors Entry X := by
  obtain ⟨ι,l,Y,m,p,hp⟩ := h
  refine flatten p fun i => ?_
  rcases hp i with ⟨E,a,b,c,L,d,j,g,⟨e⟩⟩ | u
  · obtain ⟨κ,k,A,t,q,f⟩ := (factors g).move e
    exact ⟨κ,k,A,t,q,fun j => .inl (f j)⟩
  exact one (.inr u)
end FlatBlocks
end
end PolarHeat
