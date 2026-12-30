/-
Product and exponential Hessian rules requiring only second-order germs.
-/
import PolarHeat.SecondRules
import PolarHeat.GeodesicSpray

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {g : E → Form E} {x : E} {z : E × E}

variable {G : Form E} {ι : Type} [Fintype ι] {a : ι → E}
    {f u v : E → ℝ}

omit [FiniteDimensional ℝ E]
open Real

lemma fixed_twice (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) w) (second f x v w) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hs := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have he := (hs.comp_hasDerivAt_of_eq 0 hd (by simp)).clm_apply (hasDerivAt_const (0 : ℝ) w)
  simpa only [Function.comp_def,map_zero,add_zero,second] using! he

lemma along_twice (hf : ContDiffAt ℝ 2 f x) (v : E) :
    ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f (x+t • v) := by
  have h : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
    simpa using! ((show Continuous (fun t : ℝ => x+t • v) by fun_prop).tendsto 0)
  exact (h.eventually (hf.eventually (by norm_num))).mono fun _ ht =>
    ht.differentiableAt (by norm_num)

lemma second_product (hf : ContDiffAt ℝ 2 f x) (hu : ContDiffAt ℝ 2 u x) (v w : E) :
    second (fun y => f y * u y) x v w =
      f x * second u x v w + u x * second f x v w +
      fderiv ℝ f x v * fderiv ℝ u x w + fderiv ℝ u x v * fderiv ℝ f x w := by
  have he := fixed_twice (hf.mul hu) v w
  have hd := ((fixed_line (hf.differentiableAt (by decide)) v).mul (fixed_twice hu v w)).add
    ((fixed_line (hu.differentiableAt (by decide)) v).mul (fixed_twice hf v w))
  simp only [zero_smul,add_zero] at hd
  refine he.unique ((hd.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · ring
  filter_upwards [along_twice hf v,along_twice hu v] with t ht ht'
  exact fixed_mul ht ht' w

lemma first_exp (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y => exp (f y)) x = exp (f x) • fderiv ℝ f x :=
  hf.hasFDerivAt.exp.fderiv

lemma second_exp (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    second (fun y => exp (f y)) x v w = exp (f x) *
      (second f x v w + fderiv ℝ f x v * fderiv ℝ f x w) := by
  have he := fixed_twice hf.exp v w
  have hd := (fixed_line (hf.differentiableAt (by decide)) v).exp.mul (fixed_twice hf v w)
  simp only [zero_smul,add_zero] at hd
  refine he.unique ((hd.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · ring
  filter_upwards [along_twice hf v] with t ht
  simp only [Pi.mul_apply,first_exp ht,_root_.smul_apply,smul_eq_mul]
end
end PolarHeat.Geometry
