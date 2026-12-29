/-
Separate analytic inputs from the list. The round pair has an orthogonal two-root model.
-/
import PolarHeat.SpaceList
import PolarHeat.NarrowLock
import PolarHeat.CoverReduction

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


variable [FiniteDimensional ℝ V]

/-- Standard heat analysis at a polar chart, independent of any monotonicity assertion. -/
def PolarAnalysis (g : MetricRoots X R L) : Prop :=
  ∃ (_ : MeasurableSpace X) (_ : BorelSpace X) (μ : Measure X)
    (_ : IsProbabilityMeasure μ) (K : ℝ → X → X → ℝ),
    Nonempty (LaplaceData μ K) ∧ PolarData L R (onFlat g.T K)

/-- The axis data of the simultaneous antipodal quotient, in some orthonormal coordinates. -/
def PairCoordinates (X : Type) [MetricSpace X] :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (ι : Type) (_ : Fintype ι)
    (R : ι → Factor V) (L : Submodule ℤ V) (_ : MetricRoots X R L) (i j : ι),
    CentralForm R L ∧ Lock R L i j ∧ (∀ k, k = i ∨ k = j) ∧
    space ![axis R i,axis R j] = ⊤ ∧ L = diagonal R i j

def StandardAnalysis (X : Type) [MetricSpace X] :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    (g : MetricRoots X R L), CentralForm R L → PolarAnalysis g

theorem PolarAnalysis.order [CompactSpace X] {g : MetricRoots X R L}
    (a : PolarAnalysis g) (h : PositiveForm R L) : Dichotomy X True := by
  obtain ⟨m,b,μ,i,K,⟨k⟩,p⟩ := a
  exact ⟨K,k.canonical g.T.S g.M.joining,fun _ => h.order (k.spectrum g.D) p,
    fun hn => (hn trivial).elim⟩

omit [FiniteDimensional ℝ V] in
theorem PairCoordinates.order [CompactSpace X] (h : PairCoordinates X)
    (a : StandardAnalysis X) : Dichotomy X True := by
  obtain ⟨E,n,u,f,α,t,S,H,g,i,j,q,h,c,s,e⟩ := h
  apply (a g q).order
  rw [e]
  exact positive_lock h q.periods c s

omit [FiniteDimensional ℝ V] in
theorem CartanPiece.order [CompactSpace X] (h : CartanPiece X)
    (a : StandardAnalysis X) : Dichotomy X True := by
  obtain ⟨E,n,u,f,α,t,S,H,g,c,q,l⟩ := h
  exact (a g q).order (c.positive q l)
end
end PolarHeat
