/-
The period list of any one restricted presentation implies intrinsic order for every maximal flat.
-/
import PolarHeat.IntrinsicFlatOrder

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

include q s in
theorem Restricted.flat_order (hl : FlatList Λ) : AllFlats X := by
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

  let p := R.orbit h x
  let g := R.metricRoots h x hf
  haveI := g.discrete
  haveI := g.full
  have hh : FlatList (M.periods hf) := by
    let A := (e.toLinearIsometry.comp q.J.axis).equivRange
    exact FlatList.pull A.symm (fun v => by
      rw [c _]
      change A (A.symm v) ∈ M.periods hf ↔ _
      rw [A.apply_symm_apply]) hl
  refine ⟨⟨_,p.chart_maximal hf⟩,fun S hs => intrinsic_flat_order ?_⟩
  exact ⟨F,inferInstance,inferInstance,inferInstance,M.periods hf,g.discrete,g.full,hh,
    p.all_tori hf hs⟩

end
end PolarHeat.Riemann
