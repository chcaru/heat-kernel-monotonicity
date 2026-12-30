/-
Difference quotients as smooth chord integrals, including the entire sinc function.
-/
import PolarHeat.MovingMoment
import PolarHeat.Derivatives
import PolarHeat.JacobiLog

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open Geometry MeasureTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {x y : E} {n : ℕ}

open PDE

theorem chord_gradient (h : ContDiff ℝ ∞ u) {c : ℝ} {v : E}
    (he : y-x = c • v) : c * chord 0 (D v u) x y = u y - u x := by
  have hr (s : ℝ) : HasDerivAt (fun t : ℝ => u (x+t • (y-x)))
      (c * D v u (x+s • (y-x))) s := by
    have ht : HasDerivAt (fun t : ℝ => x+t • (y-x)) (y-x) s := by
      simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const (y-x)).const_add x
    simpa only [D,he,map_smul,smul_eq_mul,Function.comp_def] using!
      ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s ht)
  have hc : Continuous fun t : ℝ => c * D v u (x+t • (y-x)) :=
    continuous_const.mul ((smoothD h v).continuous.comp (by fun_prop))
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hr t) (hc.intervalIntegrable 0 1)
  simpa only [chord,moment,intervalIntegral.integral_const_mul,one_smul,pow_zero,
    zero_smul,add_zero,add_sub_cancel] using! hh

theorem sinc_smooth : ContDiff ℝ ∞ Real.sinc := by
  have he : Real.sinc = moment 0 Real.cos := by
    funext t
    by_cases ht : t = 0
    · simp [ht,moment]
    have hd := chord_gradient (u := Real.sin) Real.contDiff_sin
      (x := (0:ℝ)) (y := t) (v := 1) (c := t) (by simp)
    have hr : D 1 sin = cos := by
      funext x
      rw [D,(hasDerivAt_sin x).hasFDerivAt.fderiv]
      simp
    rw [hr,sin_zero,sub_zero,chord,sub_zero,show (fun z : ℝ => cos (0+z)) = cos by simp] at hd
    rw [sinc_of_ne_zero ht,← hd,mul_div_cancel_left₀ _ ht]
  rw [he]
  exact moment_smooth Real.contDiff_cos 0
end
end PolarHeat.Stratum
