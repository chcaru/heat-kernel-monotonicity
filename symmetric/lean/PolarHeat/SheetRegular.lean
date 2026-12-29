/-
Reduce derivative estimates for all sheets to ordinary off-cut expansions.
-/
import PolarHeat.SheetJets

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


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]
    {a : X} {D B r t : ℝ}

open Bridge
variable {σ : ℝ → ℝ}

def RegularSheets (Q : Submodule ℤ V) (R : ι → Factor V)
    (σ : ℝ → ℝ) (T : Transvection M) (K : ℝ → X → X → ℝ) : Prop :=
  ∀ c x, InCell Q (x-c) → Single Q (x-c) →
    OffCut R (scale σ (‖x-c‖ ^ 2 / 2)) (translated K T.pole T.chart c) c x

theorem LaplaceData.sheets (p : LaplaceData μ K) (d : RadialMetric R T)
    (hσ : ∀ᶠ t in 𝓝[>] (0:ℝ), |σ t| ≤ 1) (h : RegularSheets L R σ T K) :
    SheetExpansion L R σ (translated K T.pole T.chart) := by
  obtain ⟨a,D,B,r,e⟩ := p.estimates
  have sp := p.spectrum d
  obtain ⟨A,hA⟩ := sp.expansion
  have hr := sheet_rate e A.spectrum A.positive hA
  have hs (c : V) (t) (ht : 0 < t) : translated K T.pole T.chart c t =
      fun y => A.spectrum.profile t (y-c) := by
    rw [← hA t ht];rfl
  refine ⟨?_,?_,hσ,h,?_,?_⟩
  · intro c t ht
    rw [hs c t ht]
    exact (A.spectrum.twice ht).comp (contDiff_id.sub contDiff_const)
  · intro c w hw
    funext t x
    unfold translated
    rw [show x-c = x-w-(c-w) by abel,M.period _ _ T.mem _ _ hw]
  · intro c x v ε hε
    filter_upwards [hr c x [v] ε hε,self_mem_nhdsWithin] with t hb ht
    rw [hs _ _ ht,translate_deriv (A.spectrum.twice ht),A.spectrum.slope ht]
    exact hb
  intro c x v w ε hε
  filter_upwards [hr c x [v,w] ε hε,self_mem_nhdsWithin] with t hb ht
  rw [hs _ _ ht,translate_second (A.spectrum.twice ht),A.spectrum.mixed ht]
  exact hb
end
end PolarHeat
