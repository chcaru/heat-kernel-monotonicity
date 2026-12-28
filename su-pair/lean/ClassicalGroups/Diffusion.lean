/-
The comparison factor is a subsolution at every positive contact with either component.
-/
import ClassicalGroups.LocalHeat

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

namespace Front

variable (D : Front)

theorem temporal (t x y : ℝ) :
    HasDerivAt (fun s => D.phi s x y)
      (D.c * (-D.L * D.main t x y + 2*D.L * D.back t)) t := by
  apply (((((hasDerivAt_id' t).const_mul D.L).const_sub _).exp.fun_sub
    (((hasDerivAt_id' t).const_mul (2*D.L)).const_sub _).exp).const_mul D.c).congr_deriv
  unfold main back
  ring

theorem first (t x y : ℝ) :
    HasDerivAt (fun s => D.main t s y) (D.main t x y * (-2*D.B*x)) x := by
  apply ((((((hasDerivAt_id' x).pow 2).add_const (3*y^2)).const_mul
    (-D.B)).sub_const (D.L*t)).exp).congr_deriv
  unfold main radius
  simp only [Pi.pow_apply]
  ring

theorem second (t x y : ℝ) :
    HasDerivAt (D.main t x) (D.main t x y * (-6*D.B*y)) y := by
  apply (((((((hasDerivAt_id' y).pow 2).const_mul 3).const_add (x^2)).const_mul
    (-D.B)).sub_const (D.L*t)).exp).congr_deriv
  unfold main radius
  simp only [Pi.pow_apply]
  ring

theorem pX (t : ℝ) : dx D.phi t = fun x y => D.c * (D.main t x y * (-2*D.B*x)) :=
  funext fun x => funext fun y => (((D.first t x y).sub_const _).const_mul D.c).deriv

theorem pY (t : ℝ) : dy D.phi t = fun x y => D.c * (D.main t x y * (-6*D.B*y)) :=
  funext fun x => funext fun y => (((D.second t x y).sub_const _).const_mul D.c).deriv

theorem diffuse (t x y : ℝ) :
    diffusion D.phi t x y = D.c * ((2*D.B^2 * radius x y - 2*D.B)*D.main t x y) := by
  unfold diffusion
  have hx := (((D.first t x y).fun_mul ((hasDerivAt_id' x).const_mul (-2*D.B))).const_mul D.c).deriv
  have hy := (((D.second t x y).fun_mul ((hasDerivAt_id' y).const_mul (-6*D.B))).const_mul D.c).deriv
  change deriv (fun r => dx D.phi t r y) x/2 + deriv (dy D.phi t x) y/6 = _
  rw [D.pX,D.pY,hx,hy]
  unfold radius
  ring



theorem sub (ht : 0 < t) (hp : 0 < D.phi t x y)
    (hg : ContDiff ℝ 2 (fun r => G t r y)) (hg' : ContDiff ℝ 2 (G t x))
    (hg0 : DifferentiableAt ℝ (fun u => G u x y) t) (h : Growth (G t) x y 4) :
    Subsolution (correction D.phi G (D.phi t x y)) t x y := by
  refine at_contact ?_ ?_ hg hg' (D.temporal t x y) hg0 ?_
  · unfold phi main back radius; fun_prop
  · unfold phi main back radius; fun_prop
  · have h1 : x*dx G t x y + y*dy G t x y ≤ 4*G t x y := h.le
    have hg1 := h.1
    have hb := D.hb
    have hc := D.hc
    have hm : 0 < D.main t x y := exp_pos _
    rw [D.diffuse,D.pX,D.pY]
    linear_combination D.c*G t x y * D.speed ht.le hp +
      2*D.c*D.B*D.main t x y * h1

end Front
end
end HeatKernel.FirstFoot.Triangle
