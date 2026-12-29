/-
The mixed-period obstruction forces the geometric split. For the equality of lattices no upstairs estimates are needed.
-/
import PolarHeat.ProductNecessity

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


variable [FiniteDimensional ℝ V] [CompactSpace X] {g : MetricRoots X R L}

lemma Deck.Periods.immediate (q : Periods R L Q) (e : L = Q) : Decomposition R L := by
  refine Paired.split ⟨le_antisymm (e ▸ q.sub_allowed) allowed_le,?_⟩ q
  exact fun _ _ _ h _ => ((h.separate q) (e ▸ h.flip)).elim

theorem Canonical.times {F : ℝ → X → X → ℝ} (a : Canonical F) (b : Canonical K) :
    timesOf F = timesOf K := by
  ext t
  exact and_congr_right (fun ht => by rw [a.unique b ht])

theorem PolarAnalysis.split (a : PolarAnalysis g) (q : Periods R L Q)
    (u : L ≠ Q → Upstairs g.T R Q) (k : Canonical K) (hi : (timesOf K).Infinite) :
    Decomposition R L := by
  by_cases e : L = Q
  · exact q.immediate e
  haveI := g.discrete
  obtain ⟨m,bo,μ,i,F,⟨p⟩,-⟩ := a
  have hf := p.canonical g.T.S g.M.joining
  have b := p.spectrum g.D
  rw [k.times hf,b.times] at hi
  exact MixedCover.split q ((u e).mixed q.sub hf) b.regular.1 b.regular.2 hi
end
end PolarHeat
