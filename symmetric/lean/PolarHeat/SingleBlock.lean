/-
Necessity on one block and the independent sources of cover and local interior estimates.
-/
import PolarHeat.ListedProducts

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


def Admissibility (X : Type) [MetricSpace X] :=
  ∃ D : Prop, Dichotomy X D ∧ (D → AllowedSpace X)

variable [FiniteDimensional ℝ V] {g : MetricRoots X R L} {c : Cartan R}

/-- Additional local analytic and geometric inputs used for a single root block.
On the cover the sheet sum and the cut comparisons are derived, not assumed. -/
structure BlockTheory (g : MetricRoots X R L) (c : Cartan R) : Prop where
  cover : L ≠ corootSpan R → Upstairs g.T R (corootSpan R)
  local_model : L = corootSpan R → ¬c.Listed L →
    ∀ K, Canonical K → c.Edge (onFlat g.T K)

variable [CompactSpace X]

theorem BlockTheory.result (b : BlockTheory g c) (h : CentralForm R L) (a : PolarAnalysis g) :
    Dichotomy X (c.Listed L) := by
  obtain ⟨m,bo,μ,i,K,⟨k⟩,p⟩ := a
  haveI := g.discrete
  have hp := k.canonical g.T.S g.M.joining
  have hd : PolarModel c L (onFlat g.T K) :=
    ⟨h,p,fun e => (b.cover e).pure h g.weyl hp,fun e hn => b.local_model e hn K hp⟩
  exact ⟨K,hp,hd.classify (k.spectrum g.D)⟩

theorem BlockTheory.admissible (b : BlockTheory g c) (h : CentralForm R L)
    (a : StandardAnalysis X) : Admissibility X :=
  ⟨_, b.result h (a g h), fun hc => Or.inr (Or.inr
    ⟨V,inferInstance,inferInstance,inferInstance,ι,inferInstance,R,L,g,c,h,hc⟩)⟩
end
end PolarHeat
