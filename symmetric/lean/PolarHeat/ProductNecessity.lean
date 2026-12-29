/-
Use intrinsic product heat and the finite-exception theorem in the factors to recognize every surviving space.
-/
import PolarHeat.ComponentLabels

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


variable {τ : Type} [Fintype τ] {Y : τ → Type} [∀ i, MetricSpace (Y i)]
    [Nonempty X] [CompactSpace X]

theorem MetricProduct.necessary (P : MetricProduct X Y) (a : ∀ i, Admissibility (Y i))
    (k : Canonical K) (h : (timesOf K).Infinite) : SpaceList X := by
  haveI : ∀ i, CompactSpace (Y i) := P.factor_compact
  choose D hd ha using a
  have hc := k.classify (Dichotomy.product P hd)
  have hy : ∀ i, D i := by_contra (fun he => h (hc.negative he))
  exact P.listed (fun i => ha i (hy i))

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

def DeRhamData (X : Type) [MetricSpace X] (R : ι → Factor V) (L : Submodule ℤ V) : Prop :=
  ∃ (U : Type) (_ : MetricSpace U) (Y : Piece R L → Type) (_ : ∀ i, MetricSpace (Y i))
    (p : Presentation X U R L Y), ComponentLabels p

theorem DeRhamData.necessary (p : DeRhamData X R L) (a : FactorTheory X) (q : CentralForm R L)
    (d : Decomposition R L) (k : Canonical K) (h : (timesOf K).Infinite) : SpaceList X := by
  obtain ⟨U,m,Z,n,P,hp⟩ := p
  exact (P.product d).necessary (hp.admissible q d a) k h
end
end PolarHeat
