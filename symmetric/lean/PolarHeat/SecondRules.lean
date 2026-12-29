/-
Differentiation of fixed directions through finite sums and
Gaussian factors. The two directions are not interchanged.
-/
import PolarHeat.FacetHessian
import PolarHeat.Jet

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {f g : V → ℝ} {x v w : V}

lemma fixed_line (hf : DifferentiableAt ℝ f x) (v : V) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x) (by simp)

lemma fixed_second (hf : ContDiff ℝ 2 f) (x v w : V) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) w) (second f x v w) 0 := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hs := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have he := (hs.comp_hasDerivAt_of_eq 0 hd (by simp)).clm_apply (hasDerivAt_const (0 : ℝ) w)
  simpa only [Function.comp_def, map_zero, add_zero, second] using! he

lemma fixed_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : V) :
    fderiv ℝ (fun y => f y * g y) x v =
      f x * fderiv ℝ g x v + g x * fderiv ℝ f x v := by
  rw [(hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  rfl

lemma second_mul (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x v w : V) :
    second (fun y => f y * g y) x v w =
      f x * second g x v w + g x * second f x v w +
      fderiv ℝ f x v * fderiv ℝ g x w + fderiv ℝ g x v * fderiv ℝ f x w := by
  have hf' := hf.differentiable (by norm_num)
  have hg' := hg.differentiable (by norm_num)
  have he := fixed_second (hf.mul hg) x v w
  have hd := ((fixed_line (hf' x) v).mul (fixed_second hg x v w)).add
    ((fixed_line (hg' x) v).mul (fixed_second hf x v w))
  simp only [zero_smul, add_zero] at hd
  refine he.unique ((hd.congr_deriv ?_).congr_of_eventuallyEq ?_)
  · ring
  exact Eventually.of_forall fun _ => fixed_mul (hf' _) (hg' _) w

lemma fixed_sum {ι : Type*} [Fintype ι] {f : ι → V → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (x v : V) : fderiv ℝ (fun y => ∑ i, f i y) x v = ∑ i, fderiv ℝ (f i) x v := by
  exact (fixed_line ((fun i (_ : i ∈ univ) => hf i x) |> DifferentiableAt.fun_sum) v).unique
    (HasDerivAt.fun_sum fun i _ => fixed_line (hf i x) v)

lemma second_sum {ι : Type*} [Fintype ι] {f : ι → V → ℝ} (hf : ∀ i, ContDiff ℝ 2 (f i))
    (x v w : V) : second (fun y => ∑ i, f i y) x v w = ∑ i, second (f i) x v w := by
  have he := fixed_second (ContDiff.sum (s := univ) (f := f) fun i _ => hf i) x v w
  simp only [fixed_sum (fun i => (hf i).differentiable (by norm_num))] at he
  exact he.unique (HasDerivAt.fun_sum fun i _ => fixed_second (hf i) x v w)
end
end PolarHeat
