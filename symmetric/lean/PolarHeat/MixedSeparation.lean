/-
Allow compact covers containing a torus. Conjugacy is needed on specific root walls only.
-/
import PolarHeat.OrientedWall
import PolarHeat.CouplingTheorem
import PolarHeat.VolumeScale

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Bridge MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {k : ℝ → X → X → ℝ} {σ : ℝ → ℝ}
    [FiniteDimensional ℝ V] {Q : Submodule ℤ V} [DiscreteTopology Q]
    {M : LocalFlats X Q} {a : X} {f : V → X} {x v w : V}

open PDE Deck

variable {ι τ : Type} [Fintype ι] [Fintype τ] {R : ι → Factor V}
    {W : τ → V} {L H : Submodule ℤ V} {z ξ : V}


variable [DiscreteTopology L]

theorem SheetEstimates.split (p : Periods R L Q) (h : SheetEstimates M μ k σ a f)
    (hm : M.CompleteChart f) (rot : ∀ i, Rotation f (axis R i) a)
    (tr : Transversal L Q W) (h₀ : ∃ i,W i = 0)
    (s : SheetExpansion Q R σ (translated k a f))
    (r : RegularKernel L (liftedKernel k a f W)) (r₂ : TwiceRegular L (liftedKernel k a f W))
    (hi : (good L (liftedKernel k a f W)).Infinite) :
    Decomposition R L := by
  have he : L = Deck.allowed R L := by
    refine le_antisymm (by_contra ?_) allowed_le
    intro hn
    obtain ⟨z,hz⟩ := outside_exists allowed_le hn
    have hq := p.sub_allowed
    have hc := p.central hz hq
    have hv := p.generator (h.tight p hz hq hm rot tr.periods h₀ r hi) hc
      (hz.normal hq s tr hc r₂ hi)
    exact hz.away (Submodule.subset_span ⟨hz.mem,hv⟩)
  refine Deck.Paired.split ⟨he,?_⟩ p
  intro i j l hj hl
  by_contra hn
  have hf : Fork R L i j l := ⟨hj,hl,hn⟩
  exact hi (hf.exclude p he tr s r)

/-- Q can contain pure Euclidean periods. The group of sheets is
finite, and the heat normalization between probability and Riemannian
volume is a single positive multiplier. -/
def MixedCover (R : ι → Factor V) (L Q : Submodule ℤ V) (G : ℝ → V → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y) (_ : CompactSpace Y)
    (ν : Measure Y) (_ : IsProbabilityMeasure ν) (_ : DiscreteTopology Q)
    (P : LocalFlats Y Q) (k : ℝ → Y → Y → ℝ) (σ : ℝ → ℝ) (a : Y) (f : V → Y)
    (τ : Type) (_ : Fintype τ) (W : τ → V) (C : ℝ),
    SheetEstimates P ν k σ a f ∧ P.CompleteChart f ∧ (∀ i,Rotation f (axis R i) a) ∧
    Transversal L Q W ∧ (∃ i, W i = 0) ∧ 0 < C ∧
    (∀ t, 0 < t → liftedKernel k a f W t = fun x => C * G t x) ∧
    SheetExpansion Q R σ (translated k a f)

omit [DiscreteTopology Q] in
theorem MixedCover.split {G : ℝ → V → ℝ} (p : Periods R L Q)
    (d : MixedCover R L Q G) (r : RegularKernel L G) (r₂ : TwiceRegular L G)
    (hi : (good L G).Infinite) : Decomposition R L := by
  obtain ⟨Y,dist,me,bo,co,ν,pr,di,P,k,σ,a,f,τ,ft,W,C,est,hm,rot,tr,h0,hc,he,hs⟩ := d
  refine est.split p hm rot tr h0 hs (r.multiply he) (r₂.multiply he) (hi.mono ?_)
  intro t ht
  refine ⟨ht.1,?_⟩
  rw [he t ht.1]
  exact Radial.mul hc.le ht.2
end
end PolarHeat
