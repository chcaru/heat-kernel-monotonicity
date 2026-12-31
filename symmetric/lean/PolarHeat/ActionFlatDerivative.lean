/-
Spatial differentiation commutes with the heat action in each direction of the restricted flat. The statement includes time zero.
-/
import PolarHeat.MovingInitialData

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
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

theorem Restricted.flat_derivative (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f) (v : V) :
    ∃ g : X → ℝ, Continuous g ∧ ∀ t, 0 ≤ t → ∀ x,
      fderiv ℝ (action μ K f t ∘ (q.expo ∘ q.J.axis)) x v =
        action μ K g t (q.expo (q.J.axis x)) := by
  haveI := s.compact
  obtain ⟨e,H,hH,hc,he⟩ := q.shift_data s hf
  let g := fderiv ℝ H 0 v
  refine ⟨g,g.continuous,fun t ht x => ?_⟩
  obtain ⟨L,hL⟩ := k.functional ht (q.expo (q.J.axis x))
  let F := action μ K f t ∘ (q.expo ∘ q.J.axis)
  have hu : F = L ∘ H ∘ (fun y => y-x) := by
    funext y
    simp only [Function.comp_apply,hL,hc,s.action_comp k _ hf.continuous ht,he,
      sub_add_cancel,F]
  change fderiv ℝ F x v = _
  rw [hu,← hL g]
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const x
  have hb := ((hH.differentiable (by simp) _).hasFDerivAt.comp x hd)
  change fderiv ℝ (L ∘ H ∘ (fun y => id y-x)) x v = _
  rw [((L.hasFDerivAt).comp x hb).fderiv]
  simp only [ContinuousLinearMap.comp_apply,id_eq,sub_self,ContinuousLinearMap.id_apply,g]

end
end PolarHeat.Riemann
