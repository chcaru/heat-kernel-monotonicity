/-
Second derivatives of compositions and directional derivatives of coordinate tensors.
-/
import PolarHeat.MetricTrace
import PolarHeat.FacetHessian

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]


variable {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

lemma evaluated_deriv {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : E → F →L[ℝ] Y} (hA : DifferentiableAt ℝ A x) (v : F) :
    HasFDerivAt (fun z => A z v) ((fderiv ℝ A x).flip v) x := by
  simpa using hA.hasFDerivAt.clm_apply (hasFDerivAt_const v x)

lemma tensor_deriv (hg : DifferentiableAt ℝ g x) (v w u : E) :
    fderiv ℝ (fun z => g z v w) x u = fderiv ℝ g x u v w := by
  have ht := evaluated_deriv hg v
  rw [(evaluated_deriv ht.differentiableAt w).fderiv,ht.fderiv]
  rfl

lemma twice_chain (hf : ContDiffAt ℝ 2 f (ϕ x)) (hp : ContDiffAt ℝ 2 ϕ x) (u v : E) :
    second (f ∘ ϕ) x u v = second f (ϕ x) (fderiv ℝ ϕ x u) (fderiv ℝ ϕ x v) +
      fderiv ℝ f (ϕ x) (fderiv ℝ (fderiv ℝ ϕ) x u v) := by
  have dp := (hp.differentiableAt (by decide)).hasFDerivAt
  have ha := (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hb := (hp.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have he : (fun t => fderiv ℝ (f ∘ ϕ) t v) =ᶠ[𝓝 x]
      fun t => fderiv ℝ f (ϕ t) (fderiv ℝ ϕ t v) := by
    filter_upwards [hp.eventually (by simp),
      dp.continuousAt.tendsto.eventually (hf.eventually (by simp))] with y hy hz
    rw [fderiv_comp y (hz.differentiableAt (by decide)) (hy.differentiableAt (by decide))]
    rfl
  have hl := evaluated_deriv (((hf.comp x hp).fderiv_right
    (m := 1) (by decide)).differentiableAt (by decide)) v
  have hr := (ha.hasFDerivAt.comp x dp).clm_apply (evaluated_deriv hb v)
  have he' := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he)) u
  rw [add_comm]
  exact he'

end
end PolarHeat.Geometry
