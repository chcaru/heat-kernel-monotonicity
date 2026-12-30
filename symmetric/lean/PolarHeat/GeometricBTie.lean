/-
Rank-three B tie classified intrinsically without a multiplicity table.
-/
import PolarHeat.LargerMultiplicity
import PolarHeat.ManifoldCartanEntry
import PolarHeat.TieDerivative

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

variable {D : Submodule ℤ V}

include q s in
theorem Restricted.larger {r m u : ℝ} {f : Fin (2+1) → V}
    (a : ClassicalType.Family r u 0 m f Q) (ha : m < u) : m = 1 := by
  haveI := s.compact
  obtain ⟨_,_,_,d,_⟩ := q.presentation s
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
  exact M.B_larger hf d.central.toSimple r a ha

include q s in
theorem Restricted.B_tie {r m u : ℝ} {f : Fin (2+1) → V}
    (a : ClassicalType.Family r u 0 m f Q)
    (ha : ClassicalType.vectorPrice 2 m u = ClassicalType.halfPrice 2 m u) :
    m = 1 ∧ u = 3 := by
  have he := ClassicalType.Band.equal_prices.mp ha
  have hh := q.larger s a (by linarith [a.middle])
  exact ⟨hh,by linarith⟩
end
end PolarHeat.Riemann
