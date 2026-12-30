/-
Leading value, gradient and Hessian at the source after Gaussian normalization.
-/
import PolarHeat.SpatialStart
import PolarHeat.ScaledPlaneJet
import PolarHeat.LaplacianLinear

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

namespace PlaneExpansion
variable (a : PlaneExpansion G b) (hb : 2 < b)

/-- After multiplication by the inverse pulse and the normalizing mass. -/
def profile : ℝ → D → ℝ := a.A - scaled a.d a.V

lemma profile_eq : ∀ᶠ y in 𝓝 (0:D), ∀ t, 0 < t →
    a.profile t y = G t y * a.mass * reversePulse a.d t y := by
  filter_upwards [a.formula] with y hy s hs
  simp only [profile,Pi.sub_apply,scaled,hy s hs]
  linear_combination -a.A s y * reversePulse_mul a.d hs y

lemma regular (ht : 0 < t) : ContDiff ℝ 2 (a.profile t) :=
  ((a.smooth.comp (f := fun y => (t,y))
    (contDiff_const.prodMk contDiff_id)).of_le (by decide)).sub (a.error.scaled_twice ht)

include hb

lemma initial : Tendsto (Function.uncurry a.profile) (startFilter D) (𝓝 1) := by
  have ha := (a.smooth.continuous.tendsto (0,0)).comp (start_zero (D := D))
  simpa only [Function.uncurry,Function.comp_id,a.one,sub_zero] using!
    ha.sub (a.error.scaled_value hb)

lemma gradient (v : D) :
    Tendsto (fun p => fderiv ℝ (a.profile p.1) p.2 v) (startFilter D)
      (𝓝 (fderiv ℝ (a.A 0) 0 v)) := by
  have ha := ((spatial_first a.smooth v).continuous.tendsto (0,0)).comp (start_zero (D := D))
  have hh := ha.sub (a.error.scaled_first hb v)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [start_pos] with p hp
  rw [profile,Pi.sub_apply,fderiv_sub
    ((amplitude_slice a.smooth.contDiffAt).differentiableAt (by simp))
    ((a.error.scaled_twice hp).differentiable (by norm_num) _)]
  rfl

lemma hessian (u v : D) :
    Tendsto (fun p => second (a.profile p.1) p.2 u v) (startFilter D)
      (𝓝 (second (a.A 0) 0 u v)) := by
  have ha := ((spatial_second a.smooth u v).continuous.tendsto (0,0)).comp (start_zero (D := D))
  have hh := ha.sub (a.error.scaled_mixed hb u v)
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [start_pos] with p hp
  rw [profile,Pi.sub_apply,second_sub
    ((amplitude_slice a.smooth.contDiffAt).of_le (by decide))
    (a.error.scaled_twice hp).contDiffAt]
  rfl

end PlaneExpansion
end
end PolarHeat.Riemann
