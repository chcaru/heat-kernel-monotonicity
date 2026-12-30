/-
Linear combinations and polynomial amplitudes for the model operator.
-/
import PolarHeat.MovingTransport
import PolarHeat.TwoLifts

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

lemma rational_const (R : ι → Factor V) (q x : V) (c : ℝ) :
    rationalOp R q (fun _ => c) x = 0 := by
  simp [rationalOp,euclidean,second,fderiv_const_apply]

lemma rational_add (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (R : ι → Factor V) (q x : V) :
    rationalOp R q (fun y => f y + g y) x = rationalOp R q f x + rationalOp R q g x := by
  have hc := hf.differentiable (by norm_num) x
  have hd := hg.differentiable (by norm_num) x
  simp only [rationalOp,euclidean,second_add hf hg,fderiv_fun_add hc hd,
    add_apply,mul_add,add_div,sum_add_distrib]
  ring

lemma rational_const_mul (hf : ContDiff ℝ 2 f)
    (R : ι → Factor V) (q x : V) (c : ℝ) :
    rationalOp R q (fun y => c * f y) x = c * rationalOp R q f x := by
  rw [rational_mul (f := fun _ => c) contDiffAt_const hf.contDiffAt,rational_const]
  simp

omit [FiniteDimensional ℝ V] in
lemma polynomial_derivative (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (u : ℝ) (x v : V) :
    fderiv ℝ (fun y => 1 + u * f y + u^2 * g y) x v =
      u * fderiv ℝ f x v + u^2 * fderiv ℝ g x v := by
  have hc := hf.differentiable (by simp) x
  have hd := hg.differentiable (by simp) x
  rw [fderiv_fun_add ((hc.const_mul u).const_add 1) (hd.const_mul _),
    fderiv_fun_add (differentiableAt_const _) (hc.const_mul u),fderiv_const_mul hc,fderiv_const_mul hd]
  simp

lemma rational_poly (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (R : ι → Factor V) (q x : V) (u : ℝ) :
    rationalOp R q (fun y => 1 + u * f y + u^2 * g y) x =
      u * rationalOp R q f x + u^2 * rationalOp R q g x := by
  rw [rational_add (contDiff_const.add (contDiff_const.mul hf)) (contDiff_const.mul hg),
    rational_add contDiff_const (contDiff_const.mul hf),rational_const,
    rational_const_mul hf,rational_const_mul hg,zero_add]
end
end PolarHeat.Stratum
