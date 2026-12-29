/-
Derive the tied-level law from the same geometry and heat inputs as in the monotonicity theorem.
-/
import PolarHeat.RootInvariance
import PolarHeat.FactorAnalysis

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck MeasureTheory

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {X : Type} [MetricSpace X] {K : ℝ → X → X → ℝ}


open Harmonic
variable [CompactSpace X] [FiniteDimensional ℝ V] {g : MetricRoots X R L}

theorem PolarAnalysis.bands (p : PolarAnalysis g) (q : CentralForm R L) (k : Canonical K) :
    ∃ (τ : Type) (D : Spectrum V τ), Harmonic.Law L R D ∧
      ∀ t, 0 < t → g.M.Profile (K t) (D.profile t) := by
  haveI := g.discrete
  obtain ⟨m,b,μ,i,F,⟨a⟩,h⟩ := p
  have hk := a.canonical g.T.S g.M.joining
  have s := a.spectrum g.D
  obtain ⟨B,hB⟩ := s.expansion
  let D := B.spectrum
  have he (t) (ht : 0 < t) : D.profile t = onFlat g.T F t := (hB t ht).symm
  have hp (t) (ht : 0 < t) : Periodic L (D.profile t) := by
    rw [he t ht]
    exact s.periodic t ht
  refine ⟨_,D,⟨⟨q,B.positive,hp,?_,?_⟩,g.weyl,g.dimensions,?_,?_⟩,?_⟩
  · intro j t ht x
    rw [he _ ht]
    exact g.invariant hk q _ ht _
  · intro t ht x hx
    rw [he _ ht]
    exact (h.equation t ht x hx).congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun u hu => congrFun (he u hu) x)
  · intro t ht
    rw [he _ ht]
    exact h.positive _ ht
  · intro x hx
    refine (concentrates h.germ s.periodic x hx).congr' ?_
    filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with z hz
    exact congrFun (hB _ hz) _
  intro t ht
  rw [he _ ht,k.unique hk ht]
  exact s.profile t ht

theorem PolarAnalysis.rise (p : PolarAnalysis g) (q : CentralForm R L) (k : Canonical K)
    (h : ∀ {τ : Type} (D : Spectrum V τ), Harmonic.Law L R D → NormalRise L D.profile) :
    LastingRise K := by
  haveI : Nonempty X := ⟨g.T.pole⟩
  obtain ⟨τ,D,d,u⟩ := p.bands q k
  apply (h D d).metric (M := g.M) (D.regular d.periodic)
  exact fun t ht => ⟨1,one_pos,by simpa using u t ht⟩
end
end PolarHeat
