/-
Compute the remaining ranks directly from the frames and the certified fundamental weights.
-/
import PolarHeat.DiagramMultiplicity
import PolarHeat.SimplexRank
import PolarHeat.FrameDimension

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

theorem e_rank (c : ESeries m) (g : Exceptional.Diagram ρ p) : Module.finrank ℝ V = m := by
  have hl : LinearIndependent ℝ p := by
    rw [Fintype.linearIndependent_iff]
    intro f h i
    have t := congrArg (fun z => ⟪z,Exceptional.weights c.table p i⟫) h
    simpa [sum_inner,real_inner_smul_left,(g.frame c.certified.checked c.certified.orbits).pair,
      g.pos.ne'] using t
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hl g.span.ge),Fintype.card_fin]

theorem square_rank [FiniteDimensional ℝ V] {p : Fin (m+1) → V} (h : ClassicalType.Chart ρ p) :
    Module.finrank ℝ V = m+1 := by
  rw [h.hf.rank h.spans,Fintype.card_fin]

theorem triangle_rank {s l : ℝ} (d : Triangular ρ s l a b R) :
    Module.finrank ℝ V ≤ 2 := by
  have ht := finrank_range_le_card (R:=ℝ) ![a,b]
  rw [Set.finrank,← space,d.span,finrank_top,Fintype.card_fin] at ht
  exact ht

end
end PolarHeat.Dynkin
