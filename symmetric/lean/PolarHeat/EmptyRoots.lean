/-
When the restricted root system is empty the exponential identifies the entire manifold with its flat torus.
-/
import PolarHeat.RestrictedPresentation
import PolarHeat.FlatSlice
import PolarHeat.RootInvariance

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

theorem axis_surjective_of_empty [IsEmpty ι] (J : JacobiFrame Q) : Function.Surjective J.axis := by
  intro w
  let U := J.axis.toLinearMap.range
  have h₁ : Uᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    have h := J.resolve z
    rw [U.starProjection_apply_eq_zero_iff.mpr hz,norm_zero,Finset.sum_of_isEmpty] at h
    rw [Submodule.mem_bot];exact norm_eq_zero.mp (by nlinarith)
  exact (show w ∈ U from by rw [Submodule.orthogonal_eq_bot_iff.mp h₁];trivial)

include s in
omit [FiniteDimensional ℝ V] in
theorem Restricted.shortest (x : X) :
    ∃ v, q.expo v = x ∧ ‖v‖ = dist (q.expo 0) x := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨e,he⟩ := q.initial
  obtain ⟨v,hv,hn⟩ := (R.orbit h (q.expo 0)).shortest x
  exact ⟨e.symm v,by rw [R.agree h q e he,e.apply_symm_apply];exact hv,
    (e.symm.norm_map _).trans hn⟩

include q s in
theorem Restricted.empty_roots [IsEmpty ι] :
    ∃ (_ : DiscreteTopology Λ) (_ : IsZLattice ℝ Λ), Nonempty (X ≃ᵢ Flat Λ) := by
  haveI := s.compact
  obtain ⟨g,-,he,_⟩ := q.presentation s
  haveI := g.discrete
  haveI := g.full
  have hu : Function.Surjective q.expo := fun x => by
    obtain ⟨v,hv,-⟩ := q.shortest s x
    exact ⟨v,hv⟩
  have hg : Function.Surjective g.T.chart := by
    rw [he]; exact hu.comp (axis_surjective_of_empty q.J)
  have hp : Function.Surjective (proj Λ) := QuotientAddGroup.mk'_surjective _
  refine ⟨inferInstance,inferInstance,compare_quotients hg hp (fun a b => ?_)⟩
  have ht := g.M.distance (g.complete b) (a-b)
  rw [add_sub_cancel] at ht
  rw [dist_comm,ht,dist_eq_norm,← map_sub]

end
end PolarHeat.Riemann
