/-
The time equations, their variations and the exact derivative of the endpoint map at rest.
-/
import PolarHeat.PathVariation

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open MeasureTheory
open scoped unitInterval

variable [CompleteSpace E]

namespace Flow

variable {f : E → E} {a : E} {A : E →L[ℝ] E} {U : E → C(I,E)}


lemma integral_step {u w : C(I,E)} {b : E} (h : u = ContinuousMap.const I b + integrate w) :
    u 0 = b ∧ ∀ t : I, HasDerivWithinAt (u ∘ clamp) (w t) I (t:ℝ) := by
  subst u
  refine ⟨by simp,fun t => ?_⟩
  exact (integrate_deriv w t).const_add b

lemma paths (H : Flow f U a) (hf : Continuous f) :
    ∀ᶠ x in 𝓝 a, U x 0 = x ∧
      ∀ t : I, HasDerivWithinAt (U x ∘ clamp) (f (U x t)) I (t:ℝ) := by
  filter_upwards [H.path_identity hf] with x hx
  exact integral_step hx

lemma tangents (H : Flow f U a) (hf : ContDiff ℝ ∞ f) :
    ∀ᶠ x in 𝓝 a, ∀ v, fderiv ℝ U x v 0 = v ∧
      ∀ t : I, HasDerivWithinAt (fderiv ℝ U x v ∘ clamp)
        (fderiv ℝ f (U x t) (fderiv ℝ U x v t)) I (t:ℝ) := by
  filter_upwards [H.variational hf] with x hx v
  exact integral_step (hx v)

theorem initial_derivative (H : Flow f U a) (hf : ContDiff ℝ ∞ f) (hd : HasFDerivAt f A a)
    (hn : ∀ u, A (A u) = 0) (v : E) (t : I) :
    fderiv ℝ U a v t = v + (t:ℝ) • A v := by
  let W := fderiv ℝ U a v
  have he : W = ContinuousMap.const I v + integralPart A W := by
    have h := (H.variational hf).self_of_nhds v
    rw [H.base] at h
    rw [← hd.fderiv]
    exact h
  have hh : integralPart A W = integralPart A (ContinuousMap.const I v) := by
    exact (congrArg (integralPart A) he).trans (by rw [map_add,square_zero A hn,add_zero])
  change W t = _
  rw [he,hh,ContinuousMap.add_apply,integralPart_apply,integrate_const,map_smul];rfl

end Flow
end
end PolarHeat.Geometry
