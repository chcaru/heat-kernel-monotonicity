/-
The scaled kernel tends to the leading coefficient in value, gradient and second derivatives.
-/
import PolarHeat.OffScaledJet
import PolarHeat.SpatialStart

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

namespace ExpansionAt
variable (a : ExpansionAt x G d F b) (hb : 2 < b)

/-- After multiplication by the inverse pulse and the normalizing mass. -/
def profile : ℝ → D → ℝ := F - scaled d a.V

lemma profile_eq : ∀ᶠ y in 𝓝 x, ∀ t, 0 < t →
    a.profile t y = G t y * a.mass * reversePulse d t y := by
  filter_upwards [a.formula] with y hy s hs
  simp only [profile,Pi.sub_apply,scaled,hy s hs]
  linear_combination -F s y * reversePulse_mul d hs y

lemma regular (ht : 0 < t) : ContDiff ℝ 2 (a.profile t) :=
  ((a.smooth.comp (f := fun y => (t,y))
    (contDiff_const.prodMk contDiff_id)).of_le (by decide)).sub (a.error.scaled_twice ht)

include hb

lemma initial : Tendsto (Function.uncurry a.profile) (atStart x) (𝓝 (F 0 x)) := by
  have ha := (a.smooth.continuous.tendsto (0,x)).comp atStart_zero
  have hv := a.error.scaled_value (l := 0) hb
  simp only [pow_zero,div_one] at hv
  simpa only [Function.uncurry,Function.comp_id,sub_zero] using! ha.sub hv

lemma gradient (v : D) :
    Tendsto (fun p => fderiv ℝ (a.profile p.1) p.2 v) (atStart x)
      (𝓝 (fderiv ℝ (F 0) x v)) := by
  have ha := ((spatial_first a.smooth v).continuous.tendsto (0,x)).comp atStart_zero
  have hv := a.error.scaled_first (l := 0) hb v
  simp only [pow_zero,div_one] at hv
  have hh := ha.sub hv
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [atStart_pos] with p hp
  rw [profile,Pi.sub_apply,fderiv_sub
    ((amplitude_slice a.smooth.contDiffAt).differentiableAt (by simp))
    ((a.error.scaled_twice hp).differentiable (by norm_num) _)]
  rfl

lemma hessian (u v : D) :
    Tendsto (fun p => second (a.profile p.1) p.2 u v) (atStart x)
      (𝓝 (second (F 0) x u v)) := by
  have ha := ((spatial_second a.smooth u v).continuous.tendsto (0,x)).comp atStart_zero
  have hv := a.error.scaled_mixed (l := 0) hb u v
  simp only [pow_zero,div_one] at hv
  have hh := ha.sub hv
  rw [sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [atStart_pos] with p hp
  rw [profile,Pi.sub_apply,second_sub
    ((amplitude_slice a.smooth.contDiffAt).of_le (by decide))
    (a.error.scaled_twice hp).contDiffAt]
  rfl

end ExpansionAt
end
end PolarHeat.Riemann
