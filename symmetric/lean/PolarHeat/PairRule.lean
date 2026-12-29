/-
Global restriction on the period group, including exclusion of all nonsplit blocks of size at least three.
-/
import PolarHeat.TripodSign
import PolarHeat.Separation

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
    {W : τ → V} {L : Submodule ℤ V} [DiscreteTopology L]
    {Y : Type*} [MetricSpace Y] [Nonempty Y] {P : LocalFlats Y L}
    {K : ℝ → Y → Y → ℝ} {i j l : ι}

theorem Deck.Fork.exclude {G : V → ℝ → V → ℝ} (h : Fork R L i j l) (p : Periods R L Q)
    (hL : L = Deck.allowed R L) (tr : Transversal L Q W)
    (s : SheetExpansion Q R σ G) (r : RegularKernel L (totalKernel G W)) :
    (good L (totalKernel G W)).Finite := by
  classical
  have hl := h.location p hL
  refine hl.tangent_test tr s r (h.triple p hL).contact (v := along R i j l)
    (fun c hc => (h.all_three p hL ((hl.points c).mp hc)).1) ?_
  apply ne_of_lt
  apply sum_neg
  · intro c hc
    exact mul_neg_of_pos_of_neg (exp_pos _) (h.all_three p hL ((hl.points c).mp hc)).2
  exact ⟨0,by simp⟩

structure Deck.Paired (R : ι → Factor V) (L : Submodule ℤ V) : Prop where
  generated : L = Deck.allowed R L
  disjoint : ∀ i j l, Lock R L i j → Lock R L i l → j = l

omit [Fintype ι] [FiniteDimensional ℝ V] [DiscreteTopology L] in
lemma Deck.Lock.symm (h : Lock R L i j) : Lock R L j i :=
  ⟨⟨h.ne.symm,h.right,h.left,h.length.symm,h.multiplicity.symm⟩,
    by rw [add_comm]; exact h.flip,h.other⟩

/-- All mixed generators outside the split factors are pair flips in a matching.
Their metric radii and root multiplicities agree. -/
theorem QuotientHeat.paired (h : QuotientHeat P K M μ k σ a f W) (p : Periods R L Q)
    (tr : Transversal L Q W) (s : SheetExpansion Q R σ (translated k a f))
    (r : TwiceRegular L (liftedKernel k a f W)) (hi : (timesOf K).Infinite) :
    Deck.Paired R L := by
  have he := h.separate p tr s r hi
  refine ⟨he,?_⟩
  intro i j l hj hl
  by_contra hn
  have hf : Fork R L i j l := ⟨hj,hl,hn⟩
  exact (hi.mono h.transfer) (hf.exclude p he tr s h.regular)
end
end PolarHeat
