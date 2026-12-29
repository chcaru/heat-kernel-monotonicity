/-
Quantified coupling theorem with the period decomposition and exact double quotient.
-/
import PolarHeat.Simultaneous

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
    {K : ℝ → Y → Y → ℝ}

structure Deck.Decomposition (R : ι → Factor V) (L : Submodule ℤ V) : Prop where
  paired : Paired R L
  finite : (sectors R L).Finite
  full : (⨆ S ∈ sectors R L, S) = ⊤
  orthogonal : ∀ S ∈ sectors R L, ∀ T ∈ sectors R L, S ≠ T →
    ∀ x ∈ S, ∀ y ∈ T, ⟪x,y⟫ = 0
  periods : L = ⨆ S ∈ sectors R L, within L S
  factors : ∀ S ∈ sectors R L, S = (curved R)ᗮ ∨ (∃ i, S = block R i) ∨
    ∃ i j, Lock R L i j ∧ S = block R i ⊔ block R j ∧
      within L S = diagonal R i j

omit [DiscreteTopology L] [DiscreteTopology Q] in
theorem Deck.Paired.split (h : Paired R L) (p : Periods R L Q) :
    Deck.Decomposition R L := by
  refine ⟨h,finite_sectors R L,spanning R L,
    fun _ hs _ ht he _ hx _ hy => h.orthogonal hs ht he hx hy,h.decomposition p,?_⟩
  rintro _ (rfl|⟨i,rfl⟩)
  · exact Or.inl rfl
  by_cases he : ∃ j, Lock R L i j
  · obtain ⟨j,hj⟩ := he
    exact Or.inr (Or.inr ⟨i,j,hj,sector_pair h hj,hj.lattice p h⟩)
  exact Or.inr (Or.inl ⟨i,sector_block he⟩)

theorem QuotientHeat.decomposition (h : QuotientHeat P K M μ k σ a f W) (p : Periods R L Q)
    (tr : Transversal L Q W) (s : SheetExpansion Q R σ (translated k a f))
    (r : TwiceRegular L (liftedKernel k a f W)) (hi : (timesOf K).Infinite) :
    Deck.Decomposition R L :=
  (h.paired p tr s r hi).split p

theorem QuotientHeat.finite (h : QuotientHeat P K M μ k σ a f W) (p : Periods R L Q)
    (tr : Transversal L Q W) (s : SheetExpansion Q R σ (translated k a f))
    (r : TwiceRegular L (liftedKernel k a f W)) (hn : ¬Deck.Decomposition R L) :
    (timesOf K).Finite :=
  by_contra fun hi => hn (h.decomposition p tr s r hi)
end
end PolarHeat
