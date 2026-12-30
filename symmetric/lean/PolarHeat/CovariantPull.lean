/-
Invariance of the entire unsymmetrized tensor under an isometric change of charts.
-/
import PolarHeat.HorizontalPull
import PolarHeat.CovariantSmooth

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

namespace Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

set_option synthInstance.maxHeartbeats 130000

set_option maxHeartbeats 850000 in
theorem covariant_push {u : E → ℝ} {n : ℕ} (q : Args E n)
    (hr : ∀ᶠ z in 𝓝 q.1, Positive (g z) ∧ Pull g h ϕ z ∧
      ContDiffAt ℝ ∞ h (ϕ z) ∧ ContDiffAt ℝ ∞ f (ϕ z) ∧ u z = f (ϕ z)) :
    covariant g u n q = covariant h f n (push ϕ q) := by
  induction n with
  | zero => exact hr.self_of_nhds.2.2.2.2
  | succ n ih =>
    obtain ⟨hp,r,hd,hf,_⟩ := hr.self_of_nhds
    have eq : covariant g u n =ᶠ[𝓝 (tail q)] covariant h f n ∘ push ϕ := by
      filter_upwards [(continuousAt_fst (p := tail q)).eventually
        hr.eventually_nhds] with z hz
      exact ih z hz
    have hc := (smooth_covariant (push ϕ (tail q)) hd r.pos hf).differentiableAt
      (by simp)
    simp only [covariant]
    rw [eq.fderiv_eq,tail_push,
      fderiv_comp _ hc (push_derivative (q := tail q) r.smooth).1,
      ContinuousLinearMap.comp_apply,horizontal_push q hp r]

end Tensor
end
end PolarHeat.Geometry
