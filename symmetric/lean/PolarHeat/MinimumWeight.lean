/-
The first nonconstant energy is attained whenever the flat has positive dimension.
-/
import PolarHeat.PolarPolynomialBasis

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable [FiniteDimensional ℝ V] {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open Dynkin Module MeasureTheory
open scoped NNReal

variable [Fintype (group R)] {n : ι → ℕ} {τ : Type} {D : Spectrum V τ}

variable [DiscreteTopology L] [IsZLattice ℝ L] [Nontrivial V]

omit [Fintype (group R)] in
lemma dual_nonzero (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ u, integerOn L u ∧ u ≠ 0 := by
  obtain ⟨d,b,rfl⟩ := basis_of_periods L
  obtain ⟨i⟩ := b.index_nonempty
  refine ⟨reciprocal b i,?_,(reciprocal b).ne_zero i⟩
  intro v hv
  obtain ⟨k,hk⟩ := (Basis.mem_span_iff_repr_mem ℤ b v).mp hv i
  exact ⟨k,(dual_inner b i v).trans hk.symm⟩

omit [Fintype (group R)] in
theorem minimum_weight (p : CentralForm R L) (f : Oriented R q) :
    ∃ u, MinimumWeight R L q u := by
  classical
  letI := group.finite p
  obtain ⟨x,hx,hne⟩ := dual_nonzero L
  obtain ⟨u,ho,hd⟩ := dominant_rep f x
  have hu : u ∈ Weights R L q := ⟨orbit_integral p hx ho,hd⟩
  have hn : u ≠ 0 := by
    obtain ⟨k,rfl⟩ := ho
    exact (map_ne_zero_iff _ k.val.injective).mpr hne
  let A := {v | v ∈ Weights R L q ∧ v ≠ 0 ∧ energy R v ≤ energy R u}
  have hf : A.Finite := (finite_sublevel R L (energy R u)).subset fun _ h => ⟨h.1.1,h.2.2⟩
  obtain ⟨v,hv,hh⟩ := hf.toFinset.exists_min_image (energy R)
    ⟨u,hf.mem_toFinset.mpr ⟨hu,hn,le_rfl⟩⟩
  obtain ⟨hv,hne,he⟩ := hf.mem_toFinset.mp hv
  refine ⟨v,hv,hne,fun w hw hz => ?_⟩
  rcases le_total (energy R w) (energy R u) with h|h
  · exact hh _ (hf.mem_toFinset.mpr ⟨hw,hz,h⟩)
  exact he.trans h

end
end PolarHeat.Harmonic
