/-
Every excluded irreducible form has one fixed minimizing segment with a positive outgoing derivative for all sufficiently late times.
-/
import PolarHeat.ExceptionalBand
import PolarHeat.MetricBands
import PolarHeat.SingleBlock
import PolarHeat.ABand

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

variable [FiniteDimensional ℝ V] {c : Cartan R}

theorem Cartan.band [DiscreteTopology L] [IsZLattice ℝ L] {τ : Type} {D : Spectrum V τ}
    (d : Law L R D) (he : L = corootSpan R) (hn : ¬c.Listed L) : NormalRise L D.profile := by
  have p := d.form
  cases c with
  | line | triangular | four => exact (hn trivial).elim
  | a a =>
    rw [a.lattice p.toSimple] at he
    subst L
    exact TypeA.Weights.rise ⟨a.toFrame,a.mult.le,a.roots⟩ d
  | signed a =>
    have hc : CentralTests R L (corootSpan R) := by rw [← he];exact CentralTests.self _ _
    rw [a.lattice p.toSimple] at hc
    obtain ⟨hr,hl,hs,hL⟩ := (a.model p).alternative a.toRange hc hn
    clear he
    subst_vars
    exact a.rise d hr hs
  | exceptional t g h =>
    rw [g.lattice_eq h] at he
    subst L
    exact g.rise t h d

variable [CompactSpace X] {g : MetricRoots X R L}

theorem PolarAnalysis.late (a : PolarAnalysis g) (h : CentralForm R L)
    (u : L ≠ corootSpan R → Upstairs g.T R (corootSpan R))
    (k : Canonical K) (hn : ¬c.Listed L) : LastingRise K := by
  haveI := g.discrete
  haveI := g.full
  by_cases he : L = corootSpan R
  · exact a.rise h k (fun _ d => Cartan.band d he hn)
  obtain ⟨m,bo,μ,i,F,⟨b⟩,p⟩ := a
  have hp := b.canonical g.T.S g.M.joining
  have hd : PolarModel c L (onFlat g.T F) :=
    ⟨h,p,fun e => (u e).pure h g.weyl hp,fun e => (he e).elim⟩
  obtain ⟨γ,hγ,hd',hr⟩ := (hd.proper (b.spectrum g.D) hn he).rise
  refine ⟨γ,hγ,hd',?_⟩
  filter_upwards [hr,eventually_gt_atTop 0] with t ht hp'
  rw [k.unique hp hp']
  exact ht


theorem BlockTheory.failure (b : BlockTheory g c) (h : CentralForm R L) (a : PolarAnalysis g)
    (k : Canonical K) (hn : ¬c.Listed L) : Failure K :=
  ⟨(k.classify (b.result h a)).negative hn,a.late h b.cover k hn⟩
end
end PolarHeat
