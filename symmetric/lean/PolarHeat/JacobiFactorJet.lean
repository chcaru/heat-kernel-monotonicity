/-
Metric jet of a scaled Jacobi component with an arbitrary squared amplitude.
-/
import PolarHeat.RadialJet

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

theorem factor (a b : ℝ) : Jet (fun t => sinc (t*a)^2 * b) (-(2/3)*a^2*b) := by
  let f := fun t : ℝ => sinc (t*a)
  have d (t : ℝ) : HasDerivAt f (deriv sinc (t*a)*a) t := by
    have h := (Stratum.sinc_smooth.differentiable (by simp) (t*a)).hasDerivAt
    simpa only [one_mul] using! h.comp t ((hasDerivAt_id' t).mul_const a)
  have h : HasDerivAt f 0 0 := by
    simpa only [zero_mul,sinc_derivative.deriv] using d 0
  have h' : HasDerivAt (fun t => deriv sinc (t*a)) (-(1/3)*a) 0 := by
    have hd : HasDerivAt (deriv sinc) (-(1/3)) (0*a) := by
      rw [zero_mul];exact sinc_second
    simpa only [one_mul] using! hd.comp 0 ((hasDerivAt_id' 0).mul_const a)
  have df : Differentiable ℝ f := fun t => (d t).differentiableAt
  refine ⟨(df.pow 2).mul_const b,by simpa using (h.pow 2).mul_const b,?_⟩
  have he : deriv (fun t => sinc (t*a)^2*b) =
      fun t => 2*f t*(deriv sinc (t*a)*a)*b := by
    funext t
    simpa using! (((d t).pow 2).mul_const b).deriv
  rw [he]
  have hh := ((h.const_mul 2).fun_mul (h'.mul_const a)).mul_const b
  rw [show f 0 = 1 by simp [f],mul_zero,zero_mul,zero_add,mul_one,
    show 2 * (-(1 / 3:ℝ) * a * a) * b = -(2/3)*a^2*b by ring] at hh
  exact hh

end NormalCurvature
end
end PolarHeat
