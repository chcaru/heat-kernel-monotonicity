/-
Orthogonal frames and separated sectors preserve the list of admissible period lattices.
-/
import PolarHeat.FlatAssembly
import PolarHeat.IndependentPeriods

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y : V} {r : ℝ}

theorem Frame.flat_list [Finite ι] {f : ι → V} (h : Frame f) :
    FlatList (Submodule.span ℤ (Set.range f)) := by
  rw [Submodule.span_range_eq_iSup]
  have ho (i : ι) (_ : i ∈ Set.univ) (j : ι) (_ : j ∈ Set.univ) (hne : i ≠ j)
      (x : V) (hx : x ∈ Submodule.span ℤ {f i}) (y : V) (hy : y ∈ Submodule.span ℤ {f j}) :
      ⟪x,y⟫ = 0 := by
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [← Int.cast_smul_eq_zsmul ℝ,← Int.cast_smul_eq_zsmul ℝ,
      real_inner_smul_left,real_inner_smul_right,h.ortho _ _ hne,mul_zero,mul_zero]
  have hb (i : ι) : Block (Submodule.span ℤ {f i}) := .line _ fun e => by
    simpa [e] using h.pos i
  simpa only [Set.mem_univ,iSup_true] using FlatList.assemble
    (S := fun i => Submodule.span ℤ {f i}) Set.finite_univ (fun i _ => (hb i).list) ho

theorem Deck.Decomposition.flat_list (d : Deck.Decomposition R L)
    (hl : ∀ i : Deck.Piece R L, FlatList (Deck.within L i.val)) : FlatList L := by
  refine d.periods.symm ▸ FlatList.assemble (S := Deck.within L) d.finite
    (fun i h => hl ⟨i,h⟩) ?_
  exact fun i hi j hj he _ hx _ hy => d.orthogonal i hi j hj he _ hx.2 _ hy.2

end
end PolarHeat
