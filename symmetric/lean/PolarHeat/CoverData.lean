/-
Package the finite-cover inputs. A trivial cover requires no
short-time information about any sheets.
-/
import PolarHeat.CentralTests
import PolarHeat.QuotientCoupling

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {L Q H : Submodule ℤ V} {x y z : V} {r s l m : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open MeasureTheory

variable {G : ℝ → V → ℝ} {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {M : LocalFlats X L} {K : ℝ → X → X → ℝ}


theorem CentralTests.self (L : Submodule ℤ V) (R : ι → Factor V) : CentralTests R L L := by
  constructor
  · intro H h z hz
    exact (hz.away (h hz.mem)).elim
  intro x b hl v ht
  have ha : ∀ z, Nearest L x z → z = 0 := by
    intro z hz
    exact hl.different 0 ((hl.points _).mpr hl.cell) z ((hl.points _).mpr hz)
      (by simpa using hz.1)
  have hf (F : StrongDual ℝ V) : F v = 0 := by
    rcases le_total (F x) 0 with he|he
    · exact ht F (fun z hz => by simpa [ha z hz] using he)
    have hu := ht (-F) (fun z hz => by simpa [ha z hz] using he)
    simpa using hu
  have hv : v = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (hf (innerSL ℝ v))
  simp [hv]

def CoverData (R : ι → Factor V) (L Q : Submodule ℤ V) (G : ℝ → V → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : CompactSpace Y)
    (ν : Measure Y) (_ : IsProbabilityMeasure ν) (_ : DiscreteTopology Q)
    (P : LocalFlats Y Q) (k : ℝ → Y → Y → ℝ) (σ : ℝ → ℝ) (a : Y) (f : V → Y)
    (τ : Type) (_ : Fintype τ) (W : τ → V) (C : ℝ),
    CoverEstimates P ν k σ a f ∧ Transversal L Q W ∧ (∃ i, W i = 0) ∧ 0 < C ∧
    (∀ t, 0 < t → liftedKernel k a f W t = fun x => C * G t x) ∧
    SheetExpansion Q R σ (translated k a f)

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem CoverData.tests (base : SpectralSpace M μ K G) (h : CoverData R L Q G)
    (hn : ¬Failure K) : CentralTests R L Q := by
  obtain ⟨Y,dist,me,bo,co,ν,pr,di,P,k,σ,a,f,τ,ft,W,C,est,tr,h0,hc,he,hs⟩ := h
  haveI : Nonempty X := ⟨base.pole⟩
  exact (base.cover est tr h0 hc he).1.tests tr hs hn

theorem CoverData.split (base : SpectralSpace M μ K G) (h : CoverData R L Q G)
    (p : Deck.Periods R L Q) (hi : (timesOf K).Infinite) : Deck.Decomposition R L := by
  obtain ⟨Y,dist,me,bo,co,ν,pr,di,P,k,σ,a,f,τ,ft,W,C,est,tr,h0,hc,he,hs⟩ := h
  exact base.split est tr h0 hc he p hs hi
end
end PolarHeat
