/-
Off-cut information on the whole star of the coroot lattice for every restricted presentation.
-/
import PolarHeat.IntrinsicInterior
import PolarHeat.RestrictedPresentation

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

omit [FiniteDimensional ℝ V] in
set_option maxHeartbeats 700000 in
theorem Restricted.interior (a : V) (ha : InCell Λ a) (hs : Single Λ a) :
    Nonempty (InteriorAt Q a (fun t z => K t (q.expo 0) (q.expo (q.J.axis z)))) := by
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
  obtain ⟨r⟩ := R.roots_agree h q e he
  let c := R.periods_agree h q e he
  let d := R.metricRoots h x hf
  let A := (e.toLinearIsometry.comp q.J.axis).equivRange
  obtain ⟨p⟩ := R.interior_at h x hf s k (A a) (ha.matched c) (matched_single c hs)
  have hg : (fun t z => K t (q.expo 0) (q.expo (q.J.axis z))) =
      fun t => onFlat d.T K t ∘ A := by
    funext t z
    exact congrArg (K t (q.expo 0)) (R.agree h q e he (q.J.axis z))
  rw [hg]
  exact ⟨p.pre r⟩

theorem Restricted.star (hq : Λ = corootSpan Q) (a : V) (ha : ClassicalType.Star Q a) :
    Nonempty (InteriorAt Q a (fun t z => K t (q.expo 0) (q.expo (q.J.axis z)))) := by
  obtain ⟨g,-,-,hg,-⟩ := q.presentation s
  have h := hg.central.interior g.weyl ha
  rw [← hq] at h
  exact q.interior s k a h.1 h.2
end
end PolarHeat.Riemann
