/-
Symmetries confined to the maximal flat suffice for the pole, radial data and all invariant Cauchy data.
-/
import PolarHeat.ExtraEvolution
import PolarHeat.ExtraLaplacian
import PolarHeat.IntrinsicRestriction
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

open Harmonic

set_option maxHeartbeats 420000 in
theorem Restricted.extra (T : V ≃ₗᵢ[ℝ] V)
    (d : Extra Q Λ (fun i => Module.finrank ℝ (q.J.root i)) T) :
    (∀ f, SmoothFlat Q Λ f → regularOp Q (f ∘ T) = regularOp Q f ∘ T) ∧
    (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis (T v))) =
      K t (q.expo 0) (q.expo (q.J.axis v))) ∧
    (∀ a : ℝ → ℝ, Continuous a → ∀ t, 0 ≤ t → ∀ v,
      action μ K (fun y => a (dist (q.expo 0) y)) t (q.expo (q.J.axis (T v))) =
      action μ K (fun y => a (dist (q.expo 0) y)) t (q.expo (q.J.axis v))) ∧
    (∀ σ : X → X ≃ᵢ X, (∀ y, AtPoint E y (σ y)) → ∀ f g : X → ℝ,
      Continuous f → Continuous g → PoleInvariant σ (q.expo 0) f → PoleInvariant σ (q.expo 0) g →
      (∀ v, g (q.expo (q.J.axis v)) = f (q.expo (q.J.axis (T v)))) →
      ∀ t, 0 ≤ t → ∀ v, action μ K g t (q.expo (q.J.axis v)) =
        action μ K f t (q.expo (q.J.axis (T v)))) := by
  haveI := s.compact
  obtain ⟨m,hx,hφ,hg,-⟩ := q.presentation s
  haveI := m.discrete
  haveI := m.full
  have h (v) : dist (q.expo 0) ((q.expo ∘ q.J.axis) v) = ‖proj Λ v‖ := by
    rw [← hx,← hφ]
    exact m.M.distance m.T.mem _
  obtain ⟨R⟩ := s.reflections
  have b := q.restriction s R.s R.point
  refine ⟨fun _ hf => d.commute hg.central q.J.rank hf,
    fun t ht => b.extra_kernel k s hg.central q.J.rank d m.weyl h ht,?_,?_⟩
  · intro a ha t ht v
    let f := fun y => a (dist (q.expo 0) y)
    have hf : Continuous f := ha.comp (continuous_const.dist continuous_id)
    have hi : PoleInvariant R.s (q.expo 0) f := by
      intro u hu y
      have hs : connectedIsotropy R.s (q.expo 0) ⊆
          {u | ∃ e ∈ transvections R.s, e (q.expo 0) = q.expo 0 ∧ u = e} :=
        connectedComponentIn_subset _ _
      obtain ⟨e,_,he,rfl⟩ := hs hu
      simpa only [f,he] using congrArg a (e.dist_eq (q.expo 0) y)
    exact (b.extra_action k s hg.central q.J.rank d m.weyl hf hf hi hi
      (fun z => by simp only [f,h,d.length]) ht v).symm
  intro σ hσ f g hf hg' hi hj he t ht v
  exact (q.restriction s σ hσ).extra_action k s hg.central q.J.rank d m.weyl hf hg' hi hj he ht v

end
end PolarHeat.Riemann
