/-
Take spatial derivatives of the normalized base function and the unscaled difference.
-/
import FirstFoot.MixedVariation

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Mixed

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling

open Jets
variable {a s c t y : ℝ} {m : ℕ} {p : Coeff}

def jet1 (a s c : ℝ) (p : Coeff) (x : ℝ) :=
  a*exp (s*x)*(s*Wronskians.value c p x + Wronskians.value c (D p) x)

def jet2 (a s c : ℝ) (p : Coeff) (x : ℝ) :=
  a*exp (s*x)*(s^2*Wronskians.value c p x + 2*s*Wronskians.value c (D p) x +
    Wronskians.value c (D (D p)) x)

theorem value_first (hp : Rapid p) (a s c x : ℝ) :
    HasDerivAt (fun u => a*exp (s*u)*Wronskians.value c p u) (jet1 a s c p x) x := by
  apply (((((hasDerivAt_id' x).const_mul s).exp).const_mul a).fun_mul
    (value_deriv hp c x)).congr_deriv
  unfold jet1
  ring

theorem value_second (hp : Rapid p) (a s c x : ℝ) :
    HasDerivAt (jet1 a s c p) (jet2 a s c p x) x := by
  apply (((((hasDerivAt_id' x).const_mul s).exp).const_mul a).fun_mul
    (((value_deriv hp c x).const_mul s).fun_add (value_deriv (rapid_D hp) c x))).congr_deriv
  unfold jet2
  ring

theorem first_A (ht : 0 < t) (hn : (A m ht c).f y 0 ≠ 0) (x : ℝ) :
    ((upper m y).wr.P t x).b = jet1 ((A m ht c).f y 0) (y+1) c (P m ht c y) x :=
  Spatial.same ((upper m y).wr.horizontal t ht |>.a x)
    (value_first (rapid_P m ht c y) _ _ _ x) (eval_P ht hn)

theorem first_B (ht : 0 < t) (hn : (A m ht c).f y 0 ≠ 0) (x : ℝ) :
    ((tangent m y).wr.P t x).b - (x+g m t c y)*((upper m y).wr.P t x).b =
      (upper m y).eval t x + jet1 ((A m ht c).f y 0) (y+1) c (B m ht c y) x := by
  have he := Spatial.same ((tangent m y).derivative ht x |>.fun_sub
    (((hasDerivAt_id' x).add_const (g m t c y)).fun_mul ((upper m y).derivative ht x)))
    (value_first (rapid_B m ht c y) _ _ _ x) (eval_B ht hn)
  unfold Heat.slope at he
  linarith only [he]

theorem second_B (ht : 0 < t) (hn : (A m ht c).f y 0 ≠ 0) (x : ℝ) :
    ((tangent m y).wr.P t x).c - (x+g m t c y)*((upper m y).wr.P t x).c =
      2*((upper m y).wr.P t x).b + jet2 ((A m ht c).f y 0) (y+1) c (B m ht c y) x := by
  have he := Spatial.same (((tangent m y).wr.horizontal t ht).b x |>.fun_sub
    (((hasDerivAt_id' x).add_const (g m t c y)).fun_mul
      (((upper m y).wr.horizontal t ht).b x)))
    (((upper m y).derivative ht x).fun_add (value_second (rapid_B m ht c y) _ _ _ x))
    (first_B ht hn)
  unfold Heat.slope at he
  linarith only [he]

end Mixed

end
end HeatKernel.FirstFoot
