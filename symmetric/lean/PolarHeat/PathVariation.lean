/-
Differentiate the integral identity in the initial condition, uniformly in time.
-/
import PolarHeat.SmoothFlow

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


omit [CompleteSpace E] in
lemma tube (H : Flow f U a) {P : E → Prop} (h : ∀ᶠ x in 𝓝 a, P x) :
    ∀ᶠ x in 𝓝 a, ∀ t : I, P (U x t) := by
  obtain ⟨δ,hδ,hp⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [H.smooth.self_of_nhds.continuousAt.eventually
    (ball_mem_nhds (U a) hδ)] with x hx
  intro t
  apply hp
  rw [mem_ball]
  rw [dist_eq_norm] at hx ⊢
  have ht := ((U x - U a).norm_coe_le_norm t).trans_lt hx
  rw [H.base] at ht
  exact ht

lemma path_identity (H : Flow f U a) (hf : Continuous f) :
    U =ᶠ[𝓝 a] fun x => (ContinuousLinearMap.const ℝ I) x + integrate (post hf (U x)) := by
  filter_upwards [H.integral] with x hx
  exact ContinuousMap.ext hx

lemma variational (H : Flow f U a) (hf : ContDiff ℝ ∞ f) :
    ∀ᶠ x in 𝓝 a, ∀ v : E,
      fderiv ℝ U x v = ContinuousMap.const I v +
        integrate (act (post (hf.fderiv_right (m := ∞) (by simp)).continuous (U x))
          (fderiv ℝ U x v)) := by
  filter_upwards [H.smooth,(H.path_identity hf.continuous).eventuallyEq_nhds] with x hx he
  have hu := (hx.differentiableAt (by simp)).hasFDerivAt
  have hd := (post_deriv hf (U x)).comp x hu
  have hd' := (ContinuousLinearMap.const ℝ I (M := E)).hasFDerivAt.add
    ((integrate (E := E)).hasFDerivAt.comp x hd)
  have h := hu.unique (hd'.congr_of_eventuallyEq he)
  intro v
  exact DFunLike.congr_fun h v

end Flow
end
end PolarHeat.Geometry
