/-
Closing the classical graph gives precisely the diagonal operator on the invariant Hilbert space.
-/
import PolarHeat.ClassicalPolarGraph
import PolarHeat.DiagonalClosure

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a q : V} {e t : ℝ}

variable {A B : Functional V}
    {θ : ℝ} {f g : V → ℝ} {F G : V → ℂ}

open MeasureTheory Module
open scoped InnerProductSpace
variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V}
    [IsProbabilityMeasure μ] {n : ι → ℕ} {s : ℝ}

namespace Average
variable (b : Average L μ K)
include b

variable [FiniteDimensional ℝ V] {X Y Z : Lp ℂ 2 μ}

lemma sum_pair (R : ι → Factor V) (n : ι → ℕ) :
    ∀ x ∈ b.classicalGraph R n, ∀ y ∈ b.classicalGraph R n, x+y ∈ b.classicalGraph R n := by
  rintro x ⟨F,G,h,hf,hg⟩ y ⟨U,W,k,hu,hw⟩
  refine ⟨_,_,h.add k,?_,?_⟩
  · rw [Prod.fst_add,← hf,← hu,b.lift_add R n h.first.1 k.first.1]
  rw [Prod.snd_add,← hg,← hw,b.lift_add R n h.second.1 k.second.1]

lemma classical_level (hx : X ∈ b.band R n t) :
    (X,(t:ℂ) • X) ∈ b.classicalGraph R n := by
  obtain ⟨F,hf,rfl⟩ := b.mem_band.mp hx
  exact ⟨_,_,hf.classical,rfl,b.lift_smul R n hf.cont _⟩

variable [DiscreteTopology L] [IsZLattice ℝ L]

theorem diagonal (p : CentralForm R L) (w : Weyl R) (hn : Natural R n) :
    Diagonal (b.hilbert R n) (b.band R n) :=
  ⟨b.band_finite p w hn,fun {_ _ _ _} => b.bands_orthogonal p hn,b.total p w n⟩

theorem operator_eq (p : CentralForm R L) (w : Weyl R) (hn : Natural R n) :
    b.operatorGraph R n = MatrixGraph (b.hilbert R n) (b.band R n) := by
  apply (b.diagonal p w hn).closure_core _ (b.inclusion p hn) _ (b.sum_pair R n)
    (fun _ _ => b.classical_level)
  simpa using b.classical_level ((b.band R n 0).zero_mem)

end Average

end
end PolarHeat.Harmonic
