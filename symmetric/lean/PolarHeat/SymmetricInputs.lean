/-
Conditional global classification, including a separate fixed-segment result for irreducible blocks.
-/
import PolarHeat.RegularCover
import PolarHeat.IrreducibleRise
import PolarHeat.SymmetricClassification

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


open Deck.Presentation
variable [FiniteDimensional ℝ V] {g : MetricRoots X R L} {c : Cartan R}
    {K : ℝ → X → X → ℝ}

structure BlockInputs (g : MetricRoots X R L) (c : Cartan R) : Prop where
  cover : L ≠ corootSpan R → CoverInputs g.T R (corootSpan R)
  face : L = corootSpan R → ¬c.Listed L → ∀ K, Canonical K → c.Edge (onFlat g.T K)

lemma BlockInputs.theory (b : BlockInputs g c) (q : CentralForm R L) : BlockTheory g c :=
  ⟨fun h => (b.cover h).upstairs q,b.face⟩

/-- Labels for the slices of the de Rham cover. -/
structure SliceInputs {U : Type} [MetricSpace U] {Y : Piece R L → Type}
    [∀ i, MetricSpace (Y i)] (p : Presentation X U R L Y) : Prop where
  flat : ∀ s : Piece R L, s.val = (curved R)ᗮ → Nonempty (p.FlatLabel s)
  antipodes : ∀ (s : Piece R L) i j, Lock R L i j → s.val = block R i ⊔ block R j →
    Nonempty (p.RoundLabel s i j)
  chart : ∀ (s : Piece R L) i, s.val = block R i →
    ∃ (g : MetricRoots (p.Component s) (rootsIn R s.val) (periodsIn L s.val))
      (c : Cartan (rootsIn R s.val)), BlockInputs g c

/-- Structural hypotheses remaining for the general symmetric-space application. -/
structure SymmetricInputs (g : MetricRoots X R L) : Prop where
  roots : Simple R
  nonzero : ∀ i, (R i).a ≠ 0
  analysis : ∀ {τ : Type} [Fintype τ] {Y : τ → Type} [∀ i, MetricSpace (Y i)],
    MetricProduct X Y → ∀ i, RegularAnalysis (Y i)
  round : ∀ {τ : Type} [Fintype τ] {Y : τ → Type} [∀ i, MetricSpace (Y i)],
    MetricProduct X Y → ∀ i, Round.Joint (Y i) → PairCoordinates (Y i)
  cover : L ≠ compactPeriods R L → CoverInputs g.T R (compactPeriods R L)
  slices : Decomposition R L →
    ∃ (U : Type) (_ : MetricSpace U) (Y : Piece R L → Type) (_ : ∀ i, MetricSpace (Y i))
      (p : Presentation X U R L Y), SliceInputs p

variable [CompactSpace X]

theorem SymmetricInputs.background (h : SymmetricInputs g) : Background g := by
  haveI : Nonempty X := ⟨g.T.pole⟩
  have q := g.central h.roots h.nonzero
  refine ⟨q,⟨?_,h.round⟩,fun e => (h.cover e).upstairs q,?_⟩
  · intro τ n Y m P i V₁ b u f α j S H g₁ h₁
    haveI := P.factor_compact i
    exact RegularAnalysis.standard (h.analysis P i) g₁ h₁
  · intro d
    obtain ⟨U,m,Y,f,p,b⟩ := h.slices d
    refine ⟨U,m,Y,f,p,b.flat,b.antipodes,?_⟩
    intro s i hi
    obtain ⟨g,c,a⟩ := b.chart s i hi
    exact ⟨g,c,a.theory (Deck.central_restrict q s.val)⟩

theorem SymmetricInputs.classify (h : SymmetricInputs g) :
    (∃ F, Canonical (X := X) F) ∧ ∀ K, Canonical (X := X) K →
      List.TFAE [¬BddAbove (timesOf K),(timesOf K).Infinite,SpaceList X,
        ∀ t, 0 < t → StrictlyDecreases (K t)] := by
  obtain ⟨F,hF,_⟩ := h.background.existence
  exact ⟨⟨F,hF⟩,fun _ k => h.background.equivalent k⟩

theorem BlockInputs.failure (b : BlockInputs g c) (s : Simple R)
    (nz : ∀ i, (R i).a ≠ 0) (a : RegularAnalysis X) (k : Canonical K) (hn : ¬c.Listed L) :
    Failure K :=
  (b.theory (g.central s nz)).failure (g.central s nz) (a.standard g (g.central s nz)) k hn
end
end PolarHeat
