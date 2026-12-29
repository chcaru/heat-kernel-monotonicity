/-
The probability law, heat semigroup and a Laplace resolution.
Recover the metric limit, point source, evaluation-vector regularity
and spectral data along every conjugate flat.
-/
import PolarHeat.MetricInvariance
import PolarHeat.HomogeneousLaw
import PolarHeat.IntrinsicHeat
import PolarHeat.SpectralSpace
import PolarHeat.StrongAction
import PolarHeat.GlobalSpeed

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
open JacobiFrame

variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X]


structure LaplaceData (μ : Measure X) (K : ℝ → X → X → ℝ) where
  level : Type
  fiber : level → Type
  [normed : ∀ i, NormedAddCommGroup (fiber i)]
  [hilbert : ∀ i, InnerProductSpace ℂ (fiber i)]
  [finite : ∀ i, FiniteDimensional ℂ (fiber i)]
  resolution : Resolution K fiber
  geometry : resolution.Geometry μ
  invariant : Walk.Invariant μ
  kernel : Walk.Kernel μ K
  estimates : ∃ a D B r, Walk.Estimates K a D B r

namespace LaplaceData
attribute [local instance] normed hilbert finite
variable (p : LaplaceData μ K) (s : Symmetries X) (h : Joined X)
include p s h

theorem canonical : Canonical K := by
  haveI := p.invariant.support s h
  obtain ⟨a,D,B,r,H⟩ := p.estimates
  unfold Canonical
  rw [← BorelSpace.measurable_eq (α := X)]
  exact H.heat (p.invariant.uniform s h) p.kernel

theorem source : PointSource μ K := by
  haveI := p.invariant.support s h
  obtain ⟨a,D,B,r,H⟩ := p.estimates
  have u := p.invariant.uniform s h
  obtain ⟨C,hC,hc⟩ := H.control p.kernel
  have d := hc.error p.kernel hC u H.tail
  intro x g hg
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [u.initial p.kernel d hg (half_pos he),self_mem_nhdsWithin] with t ht hp
  have hh := ht x
  change 0 < t at hp
  rw [Walk.propagate,if_neg hp.ne'] at hh
  rw [Real.dist_eq]
  exact hh.trans_lt (half_lt_self he)

end LaplaceData
end
end PolarHeat
