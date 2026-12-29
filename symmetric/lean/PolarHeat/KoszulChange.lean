/-
Differentiating a metric pullback gives the inhomogeneous transformation law for the connection.
-/
import PolarHeat.SecondComposition
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]


variable {ϕ : E → F} {x : E} {f : F → ℝ} {g : E → Form E} {h : F → Form F}

structure Pull (g : E → Form E) (h : F → Form F) (ϕ : E → F) (x : E) : Prop where
  dg : DifferentiableAt ℝ g x
  dh : DifferentiableAt ℝ h (ϕ x)
  smooth : ContDiffAt ℝ 2 ϕ x
  onto : Function.Surjective (fderiv ℝ ϕ x)
  pos : Positive (h (ϕ x))
  metric : ∀ᶠ y in 𝓝 x, ∀ v w, h (ϕ y) (fderiv ℝ ϕ y v) (fderiv ℝ ϕ y w) = g y v w

namespace Pull

set_option maxHeartbeats 800000 in
lemma derivative (r : Pull g h ϕ x) (u v w : E) :
    fderiv ℝ g x u v w =
    fderiv ℝ h (ϕ x) (fderiv ℝ ϕ x u) (fderiv ℝ ϕ x v) (fderiv ℝ ϕ x w) +
    h (ϕ x) (fderiv ℝ (fderiv ℝ ϕ) x u v) (fderiv ℝ ϕ x w) +
    h (ϕ x) (fderiv ℝ ϕ x v) (fderiv ℝ (fderiv ℝ ϕ) x u w) := by
  have ha := HasFDerivAt.comp (𝕜 := ℝ) (f := ϕ) (G := Form F) (g := h) x
    r.dh.hasFDerivAt (r.smooth.differentiableAt (by decide)).hasFDerivAt
  have hb := (r.smooth.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hc := (ha.clm_apply (evaluated_deriv hb v)).clm_apply (evaluated_deriv hb w)
  have hr := hc.congr_of_eventuallyEq
    (f₁ := fun t => g t v w) (r.metric.mono fun y hy => (hy v w).symm)
  rw [← tensor_deriv r.dg,hr.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply]
  ring

theorem transform (r : Pull g h ϕ x) (v w : E) :
    gamma (fderiv ℝ g x) v w =
      gamma (fderiv ℝ h (ϕ x)) (fderiv ℝ ϕ x v) (fderiv ℝ ϕ x w) +
        h (ϕ x) (fderiv ℝ (fderiv ℝ ϕ) x v v) (fderiv ℝ ϕ x w) := by
  have hs := r.smooth.isSymmSndFDerivAt (by simp)
  rw [gamma_apply,gamma_apply,r.derivative v v w,r.derivative w v v,hs w v,
    r.pos.symm (fderiv ℝ (fderiv ℝ ϕ) x v w)]
  ring

end Pull

end
end PolarHeat.Geometry
