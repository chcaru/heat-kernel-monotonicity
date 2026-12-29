/-
Pass from regular short-time data and the geometry of a finite cover to the cut and sheet tests.
-/
import PolarHeat.RegularAnalysis
import PolarHeat.DiagonalBridge
import PolarHeat.SheetNormalization
import PolarHeat.PeriodSandwich

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


variable [FiniteDimensional ℝ V] {Q : Submodule ℤ V}

/-- Classical cover inputs. RegularSheets is restricted to open cells.
The midpoint and moving-source estimates are consequences of the local
diagonal expansion, the spectral resolution and metric geometry. -/
def CoverInputs (T : Transvection M) (R : ι → Factor V) (Q : Submodule ℤ V) :=
  ∃ (A : Type) (_ : MetricSpace A) (_ : MeasurableSpace A) (_ : BorelSpace A) (_ : CompactSpace A)
    (μ : Measure A) (_ : IsProbabilityMeasure μ) (g : MetricRoots A R Q)
    (p : A → X) (k : ℝ → A → A → ℝ) (σ : ℝ → ℝ),
    PolarCover T g.T p ∧ Nonempty (CompactHeat g.T R μ k) ∧
    RegularSheets Q R σ g.T k

lemma CoverInputs.upstairs (h : CoverInputs T R Q) (q : CentralForm R L) : Upstairs T R Q := by
  obtain ⟨A,m,u,b,c,μ,i,g,p,k,σ,hp,⟨hc⟩,hs'⟩ := h
  have he := hc.laplace g.D
  have hb := he.bridge g.D (g.central q.toSimple q.nonzero) hc.gaussian
  have hs := hs'.diagonal (fun t ht => he.kernel.pos t ht _ _)
  exact ⟨A,m,u,b,c,μ,i,g.M,g.T,p,k,Bridge.diagWeight k g.T.pole,hp,⟨he⟩,g.rot,hb.estimates he g.D hs,
    he.sheets g.D ((hb.bounds g.T.pole).size.mono fun _ h => h.2) hs⟩
end
end PolarHeat
