/-
Equivalence of the Gram description and the usual scaled integral coordinate lattices.
-/
import PolarHeat.D4GramPeriods
import PolarHeat.TraceZeroInner

open Filter Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace FlatBlocks

open ClassicalType
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {r : ℝ} {x y a b c : V}

theorem standard : Block L ↔ Standard L := by
  constructor
  · intro h
    cases h with
    | line x hx => exact .inl ⟨x,hx,fun _ => Submodule.mem_span_singleton⟩
    | triangular r x y hp hx hy hxy =>
      refine .inr (.inl ⟨![x,y,0],r,hp,trace hx hy hxy,fun v => ?_⟩)
      simpa using triangle ![x,y,0] v
    | checkerboard r x a b c hp hx ha hb hc xa xb xc ab ac bc =>
      refine .inr (.inr ⟨rotated x a b c,r,hp,
        rotation ⟨hp,hx,ha,hb,hc,xa,xb,xc,ab,ac,bc⟩,fun v => ?_⟩)
      rw [← rotated_lattice,parity]
  rintro (⟨u,h,e⟩ | ⟨f,r,h,a,e⟩ | ⟨f,r,h,a,e⟩)
  · rw [show L = Submodule.span ℤ {u} by ext v; rw [e,Submodule.mem_span_singleton]]
    exact .line _ h
  · rw [show L = Submodule.span ℤ {f 0 - f 2,f 1 - f 2} by ext v; rw [e,triangle]]
    exact a.triangular h
  rw [show L = even f by ext v; rw [e,parity]]
  exact a.block h
end FlatBlocks
end
end PolarHeat
