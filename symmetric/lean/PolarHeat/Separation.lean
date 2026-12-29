/-
Separation of all translations between irreducible factors for infinitely many good times.
-/
import PolarHeat.MidpointLifts
import PolarHeat.TimeQuantifiers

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

open Deck PDE

def translated (k : ℝ → X → X → ℝ) (a : X) (f : V → X)
    (c : V) (t : ℝ) (x : V) := k t a (f (x-c))

variable {ι τ : Type} [Fintype ι] [Fintype τ] {R : ι → Factor V}
    {W : τ → V} {L H : Submodule ℤ V} {z : V}
    {Y : Type*} [MetricSpace Y] [Nonempty Y] {P : LocalFlats Y L}
    {K : ℝ → Y → Y → ℝ}

omit [FiniteDimensional ℝ V] [DiscreteTopology Q] [BorelSpace X] [CompactSpace X]
    [IsProbabilityMeasure μ] in
theorem QuotientHeat.transfer (h : QuotientHeat P K M μ k σ a f W) :
    timesOf K ⊆ good L (totalKernel (translated k a f) W) := by
  intro t ht
  obtain ⟨C,hC,hp⟩ := h.profile t ht.1
  exact ⟨ht.1,hp.weak.mp (fun γ hg s hs u hu hsu =>
    mul_le_mul_of_nonneg_left (ht.2 γ hg hs hu hsu) hC.le)⟩

omit [Fintype ι] in
theorem QuotientHeat.tight (h : QuotientHeat P K M μ k σ a f W)
    (p : Periods R L Q) (hz : Outside L H z) (hq : Q ≤ H)
    (hi : (timesOf K).Infinite) : Tight R z := by
  intro i hm
  by_contra! he
  exact hi ((p.cut hz hq hm he).metric (p.nonzero hm) hq
    (p.twice hm (p.central hz hq)) h)

/-- No restriction on the scales, the number of components, or the abstract deck
group. P is the base, M a compact product cover and W a complete transversal. -/
theorem QuotientHeat.separate [DiscreteTopology L]
    (h : QuotientHeat P K M μ k σ a f W) (p : Periods R L Q)
    (tr : Transversal L Q W) (s : SheetExpansion Q R σ (translated k a f))
    (r : TwiceRegular L (liftedKernel k a f W)) (hi : (timesOf K).Infinite) :
    L = Deck.allowed R L := by
  refine le_antisymm (by_contra ?_) allowed_le
  intro hn
  obtain ⟨z,hz⟩ := outside_exists allowed_le hn
  have hq := p.sub_allowed
  have hc := p.central hz hq
  have hv := p.generator (h.tight p hz hq hi) hc
    (hz.normal hq s tr hc r (hi.mono h.transfer))
  exact hz.away (Submodule.subset_span ⟨hz.mem,hv⟩)
end
end PolarHeat
