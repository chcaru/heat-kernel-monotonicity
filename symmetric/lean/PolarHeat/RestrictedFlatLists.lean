/-
For every restricted exponential presentation, the induced flat has strict intrinsic heat decrease at every positive time.
-/
import PolarHeat.OrbitFlatLists
import PolarHeat.FlatTransport
import PolarHeat.FlatFailure

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

include q in
theorem Restricted.flat_periods (hi : InfinitelyOften K) : FlatList Λ := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨e,he⟩ := q.initial
  let x := q.expo 0
  let M := R.pair h x
  let F := (e.toLinearIsometry.comp q.J.axis).range
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x) :=
    (inferInstance : FiniteDimensional ℝ E)
  have hf : M.Flat F := R.intrinsic_flat h q e he
  haveI := M.root_finite hf
  letI : Fintype (M.Root F) := Fintype.ofFinite _
  let c := R.periods_agree h q e he

  have d := (R.restricted h x hf).sectors s k hi
  exact FlatList.pull (e.toLinearIsometry.comp q.J.axis).equivRange (fun v => (c v).symm)
    ((R.orbit h x).flat_periods hf d (R.central h x hf) (s.canonical k) hi)

include q in
theorem Restricted.torus_order (hi : InfinitelyOften K) :
    ∃ (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
      ∀ K', Canonical (X := Flat Λ) K' → Strict K' := by
  haveI := s.compact
  obtain ⟨g,_⟩ := q.presentation s
  haveI := g.discrete
  haveI := g.full
  exact ⟨g.discrete,g.full,fun K' hk =>
    ((flat_complete Λ).2 K' hk).1.out 2 3 |>.mp (q.flat_periods s k hi)⟩
end
end PolarHeat.Riemann
