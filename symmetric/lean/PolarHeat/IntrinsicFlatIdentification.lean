/-
Every maximal flat is isometric to the exact period torus of any fixed restricted presentation.
-/
import PolarHeat.AllMaximalFlats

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
theorem Restricted.tori :
    ∃ (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ),
      (∃ S : Set X, MaximalFlat S) ∧
      ∀ S : Set X, MaximalFlat S → Nonempty (S ≃ᵢ Flat Λ) := by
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

  let p := R.orbit h x
  let A := (e.toLinearIsometry.comp q.J.axis).equivRange
  obtain ⟨g,-,ha,-⟩ := q.presentation s
  haveI := g.discrete
  have e₁ : p.chart F ∘ A = g.T.chart := by
    rw [ha]
    funext v
    exact (R.agree h q e he (q.J.axis v)).symm
  refine ⟨g.discrete,g.full,⟨_,p.chart_maximal hf⟩,fun S hs => ?_⟩
  obtain ⟨U⟩ := p.all_charts hf hs
  have hsur := Set.rangeFactorization_surjective (f := p.chart F) |>.comp A.surjective
  have hp : Function.Surjective (proj Λ) := QuotientAddGroup.mk'_surjective _
  suffices Nonempty ((Set.range (p.chart F)) ≃ᵢ Flat Λ) from ⟨U.trans this.some⟩
  apply compare_quotients hsur hp
  intro v w
  change dist ((p.chart F ∘ A) v) ((p.chart F ∘ A) w) = _
  have hd := g.M.distance (g.complete w) (v-w)
  rw [add_sub_cancel] at hd
  rw [e₁,dist_comm,hd,dist_eq_norm,← map_sub]

end
end PolarHeat.Riemann
