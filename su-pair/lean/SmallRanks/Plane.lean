/-
Free heat evolution in two orthogonal angular coordinates. A wave
and both of its partial derivatives solve the same heat equation.
-/
import MatrixHeat.Minimum

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

abbrev Scalar := ℝ → ℝ → ℝ → ℝ

def dx (f : Scalar) : Scalar := fun t x y => deriv (fun a => f t a y) x
def dy (f : Scalar) : Scalar := fun t x y => deriv (f t x) y

def freq (u v : ℝ) := u^2/2 + v^2/6
def tone (c : ℂ) (u v t x y : ℝ) :=
  c * Complex.exp (-(t:ℂ) * freq u v + Complex.I * ((u:ℂ) * x + (v:ℂ) * y))

inductive Flat : Scalar → Prop where
  | zero : Flat (fun _ _ _ => 0)
  | tone (c : ℂ) (u v : ℝ) : Flat (fun t x y => (tone c u v t x y).re)
  | add {f g} : Flat f → Flat g → Flat (fun t x y => f t x y + g t x y)

variable {f g : Scalar}

theorem tone_x (c : ℂ) (u v t x y : ℝ) :
    HasDerivAt (fun a : ℝ => tone c u v t a y)
      (tone (c * (Complex.I*u)) u v t x y) x := by
  unfold tone
  apply (((((hasDerivAt_id' x).ofReal_comp.const_mul (u:ℂ)).add_const ((v:ℂ)*y)).const_mul
    Complex.I).const_add (-(t:ℂ) * freq u v)).cexp.const_mul c |>.congr_deriv
  simp; ring

theorem tone_y (c : ℂ) (u v t x y : ℝ) :
    HasDerivAt (fun b : ℝ => tone c u v t x b)
      (tone (c * (Complex.I*v)) u v t x y) y := by
  unfold tone
  apply (((((hasDerivAt_id' y).ofReal_comp.const_mul (v:ℂ)).const_add ((u:ℂ)*x)).const_mul
    Complex.I).const_add (-(t:ℂ) * freq u v)).cexp.const_mul c |>.congr_deriv
  simp; ring

theorem tone_t (c : ℂ) (u v t x y : ℝ) :
    HasDerivAt (fun s : ℝ => tone c u v s x y)
      (-(freq u v:ℂ) * tone c u v t x y) t := by
  unfold tone
  apply (((hasDerivAt_id' t).ofReal_comp.neg.mul_const (freq u v:ℂ)).add_const
    (Complex.I * ((u:ℂ) * x + (v:ℂ) * y))).cexp.const_mul c |>.congr_deriv
  simp; ring

@[local fun_prop] theorem scalar_smooth : ContDiff ℝ ∞ Complex.ofReal :=
  Complex.ofRealCLM.contDiff

theorem Flat.smooth (hf : Flat f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2) := by
  induction hf with
  | zero => exact contDiff_const
  | tone c u v =>
    apply Complex.reCLM.contDiff.fun_comp (f := fun p : ℝ × ℝ × ℝ => SmallRanks.tone c u v p.1 p.2.1 p.2.2)
    unfold SmallRanks.tone
    fun_prop
  | add _ _ ih ig => exact ih.add ig

theorem Flat.x (hf : Flat f) (t y : ℝ) :
    ContDiff ℝ 2 (fun a => f t a y) :=
  by simpa [Function.comp_def] using contDiff_infty.mp (hf.smooth.comp (f := fun a : ℝ => (t,a,y)) (by fun_prop)) 2

theorem Flat.y (hf : Flat f) (t x : ℝ) : ContDiff ℝ 2 (f t x) :=
  by simpa [Function.comp_def] using contDiff_infty.mp (hf.smooth.comp (f := fun a : ℝ => (t,x,a)) (by fun_prop)) 2

theorem Flat.hasx (hf : Flat f) (t x y : ℝ) :
    HasDerivAt (fun a => f t a y) (dx f t x y) x :=
  ((hf.x t y).differentiable (by norm_num) x).hasDerivAt

theorem Flat.hasy (hf : Flat f) (t x y : ℝ) :
    HasDerivAt (f t x) (dy f t x y) y :=
  ((hf.y t x).differentiable (by norm_num) y).hasDerivAt

theorem dx_add (hf : Flat f) (hg : Flat g) :
    dx (fun t x y => f t x y + g t x y) = fun t x y => dx f t x y + dx g t x y :=
  funext fun t => funext fun x => funext fun y =>
    ((hf.hasx t x y).fun_add (hg.hasx t x y)).deriv

theorem dy_add (hf : Flat f) (hg : Flat g) :
    dy (fun t x y => f t x y + g t x y) = fun t x y => dy f t x y + dy g t x y :=
  funext fun t => funext fun x => funext fun y =>
    ((hf.hasy t x y).fun_add (hg.hasy t x y)).deriv

theorem dx_tone (c : ℂ) (u v : ℝ) :
    dx (fun t x y => (tone c u v t x y).re) =
      fun t x y => (tone (c * (Complex.I*u)) u v t x y).re :=
  funext fun t => funext fun x => funext fun y => (re_deriv (tone_x c u v t x y)).deriv

theorem dy_tone (c : ℂ) (u v : ℝ) :
    dy (fun t x y => (tone c u v t x y).re) =
      fun t x y => (tone (c * (Complex.I*v)) u v t x y).re :=
  funext fun t => funext fun x => funext fun y => (re_deriv (tone_y c u v t x y)).deriv

theorem Flat.dx (hf : Flat f) : Flat (dx f) := by
  induction hf with
  | zero =>
    have hz : SmallRanks.dx (fun _ _ _ => 0) = fun _ _ _ => 0 := by
      funext t x y
      exact (hasDerivAt_const x (0:ℝ)).deriv
    rw [hz]; exact .zero
  | tone c u v => rw [dx_tone]; exact .tone _ _ _
  | add hf hg ih ig => rw [dx_add hf hg]; exact ih.add ig

theorem Flat.dy (hf : Flat f) : Flat (dy f) := by
  induction hf with
  | zero =>
    have hz : SmallRanks.dy (fun _ _ _ => 0) = fun _ _ _ => 0 := by
      funext t x y
      exact (hasDerivAt_const y (0:ℝ)).deriv
    rw [hz]; exact .zero
  | tone c u v => rw [dy_tone]; exact .tone _ _ _
  | add hf hg ih ig => rw [dy_add hf hg]; exact ih.add ig

end
end HeatKernel.FirstFoot.SmallRanks
