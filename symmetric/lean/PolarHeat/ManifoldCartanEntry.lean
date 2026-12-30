/-
Every realized irreducible restricted system has one of the paper's Cartan presentations.
-/
import PolarHeat.GeometricMultiplicity
import PolarHeat.CrystallographicFamilies
import PolarHeat.ManifoldDiagram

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

open Deck

omit [FiniteDimensional ℝ V] in
include q s in
theorem Restricted.tie (d : Dynkin.System Q) : Dynkin.Signed.Tie Q := by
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
  intro ρ m p hm f
  exact M.tie hf d r hm f

theorem Realizes.entry (r : Realizes X Q Λ) (hc : RootConnected Q) :
    Nonempty (Cartan Q) := by
  have d := r.system hc
  obtain ⟨B,_,_,_,_,_,h,⟨p⟩⟩ := r
  exact d.cartan (p.tie h d)
end
end PolarHeat.Riemann
