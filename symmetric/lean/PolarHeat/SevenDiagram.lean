/-
The span of the displayed axes gives the diagram in genuine Euclidean space.
-/
import PolarHeat.SevenAxes

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

abbrev Space := ↥(space raw)

def axis (i : Fin 7) : Space := ⟨raw i,Submodule.subset_span (Set.mem_range_self _)⟩

theorem diagram : Diagram 1 axis := by
  refine ⟨one_pos,?_,fun i j => ?_⟩
  · apply top_unique
    intro x _
    let f := (space raw).subtype
    have he : (space axis).map f = space raw := by
      change (Submodule.span ℝ (Set.range axis)).map f = _
      rw [Submodule.map_span,← Set.range_comp]
      rfl
    have hx : f x ∈ (space axis).map f := by rw [he]; exact x.property
    obtain ⟨y,hy,h⟩ := hx
    exact (Subtype.ext h : y = x) ▸ hy
  rw [one_mul]
  exact raw_dot i j

end
end PolarHeat.Seven
