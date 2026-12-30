/-
The graph closure problem for the regular-set differential operator in L²(J).
-/
import PolarHeat.PolarGreenTest
import PolarHeat.PolarDiagonalGraph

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

/-- Graph of minus the polar operator, on C² invariant periodic functions whose
regular-set image extends continuously to the whole torus. -/
def classicalGraph (R : ι → Factor V) (n : ι → ℕ) : Set (Lp ℂ 2 μ × Lp ℂ 2 μ) :=
  {p | ∃ F G : V → ℂ, ∃ h : ClassicalPair L R F G,
    b.lift R n F h.first.1 = p.1 ∧ b.lift R n G h.second.1 = p.2}

/-- Closure in L²(J) of the classical graph. -/
def operatorGraph (R : ι → Factor V) (n : ι → ℕ) := closure (b.classicalGraph R n)

omit [FiniteDimensional ℝ V] in
lemma in_hilbert (hf : F ∈ continuousInvariant L R) (n : ι → ℕ) :
    b.lift R n F hf.1 ∈ b.hilbert R n :=
  Submodule.le_topologicalClosure _ (show _ ∈ LinearMap.range
    (b.embed R n (continuousInvariant L R) (fun _ h => h.1)) from ⟨⟨F,hf⟩,rfl⟩)

theorem inclusion (p : CentralForm R L) (hn : Natural R n) :
    b.classicalGraph R n ⊆ MatrixGraph (b.hilbert R n) (b.band R n) := by
  rintro ⟨x,y⟩ ⟨F,G,h,hx,hy⟩
  change b.lift _ _ _ _ = x at hx
  change b.lift _ _ _ _ = y at hy
  subst x y
  refine ⟨b.in_hilbert h.first n,b.in_hilbert h.second n,?_⟩
  intro t u hu
  obtain ⟨U,hU,rfl⟩ := b.mem_band.mp hu
  dsimp only
  rw [b.inner_lift,b.inner_lift,pair_comm,pair_comm (F := F)]
  exact b.green_test p hn hU.conj h

end Average

end
end PolarHeat.Harmonic
