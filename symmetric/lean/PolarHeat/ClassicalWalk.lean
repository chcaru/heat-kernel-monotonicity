/-
Identify the metric walk with the classical heat equation on every compact symmetric manifold.
-/
import PolarHeat.ManifoldLaplace
import PolarHeat.ManifoldGaussian
import PolarHeat.PlaneWalk
import PolarHeat.MaximalExpansion

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable {K : ℝ → X → X → ℝ}

/-- The estimates required for convergence of the metric walk, proved
from the classical heat equation. -/
theorem Symmetric.estimates (s : Symmetric E X) (k : HeatKernel E μ K) :
    ∃ x D B r, Walk.Estimates K x D B r := by
  haveI := s.compact
  haveI := s.connected
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  let M := R.pair h x
  obtain ⟨F,-,hf⟩ := M.flat_through 0
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  obtain ⟨p⟩ := R.logControl h x hf s k
  obtain ⟨⟨A,hA,ha⟩,hu⟩ := s.gaussian k
  exact p.estimates (R.metricRoots h x hf).D
    (fun e t ht y z => ((k.invariant E e k).2 t ht y z).symm) hA (ha _) hu

theorem Symmetric.resolved (s : Symmetric E X) (k : HeatKernel E μ K) :
    Nonempty (LaplaceData μ K) :=
  s.laplaceData k (s.estimates k)

/-- The normalized walk recovers the heat kernel relative to probability
volume, with the generator convention of the Riemannian heat equation. -/
theorem Symmetric.canonical (s : Symmetric E X) (k : HeatKernel E μ K) : Canonical K := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  haveI := k.volume.1
  obtain ⟨R⟩ := s.reflections
  obtain ⟨p⟩ := s.resolved k
  exact p.canonical R.metric R.joined
end
end PolarHeat.Riemann

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable {K : ℝ → X → X → ℝ}

omit [BorelSpace X] in
lemma HeatKernel.replace_kernel (k : HeatKernel E μ K) {L : ℝ → X → X → ℝ}
    (he : ∀ t, 0 < t → K t = L t) : HeatKernel E μ L := by
  refine ⟨k.volume,fun t ht => he t ht ▸ k.continuous t ht,?_⟩
  intro f hf
  have ha (s : ℝ) (hs : 0 ≤ s) : action μ K f s = action μ L f s := by
    rcases hs.eq_or_lt with rfl|hs
    · funext y
      simp [action]
    unfold action
    rw [he s hs]
  have h := k.solves f hf
  refine ⟨h.continuous.congr ?_,fun t ht => ha t ht.le ▸ h.twice t ht,?_⟩
  · intro p hp
    exact congrFun (ha p.1 hp.1).symm p.2
  intro t ht y
  have hh := h.equation t ht y
  rw [ha t ht.le] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs using congrFun (ha s hs.le).symm y

/-- Equivalence, for an arbitrary function of time and both endpoints,
of the metric walk condition and the classical Cauchy problem. -/
theorem Symmetric.canonical_iff (s : Symmetric E X) (K : ℝ → X → X → ℝ) :
    Canonical K ↔ ∃ ν : Measure X, HeatKernel E ν K := by
  refine ⟨fun h => ?_,fun ⟨_,k⟩ => s.canonical k⟩
  obtain ⟨ν,L,k⟩ := s.kernel.1
  haveI := s.compact
  have he := s.canonical k
  unfold Canonical at he h
  rw [← BorelSpace.measurable_eq (α := X)] at he h
  exact ⟨ν,k.replace_kernel (fun _ ht => Walk.Heat.unique he h ht)⟩
end
end PolarHeat.Riemann
