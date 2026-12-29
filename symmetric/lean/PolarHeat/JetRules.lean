/-
A calculus for Laplacian and differential at the same point.
-/
import PolarHeat.VectorSlope

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable [FiniteDimensional ℝ V] {a b c x y : V} {F G : V → ℝ}
    {u v w t i j k l r m s : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


structure Jet (x : V) (F : V → ℝ) (a : V) (t : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  grad : ∀ p, fderiv ℝ F x p = ⟪a,p⟫
  tr : (∑ i, let p := stdOrthonormalBasis ℝ V i; second F x p p) = t

namespace Jet

omit [FiniteDimensional ℝ V] in
lemma deriv (h : ContDiff ℝ ∞ F) (p x : V) :
    HasDerivAt (fun s : ℝ => F (x+s • p)) (fderiv ℝ F x p) 0 :=
  fixed_line (h.differentiable (by simp) x) p

omit [FiniteDimensional ℝ V] in
lemma rule (h : ContDiff ℝ ∞ F) (p x : V) :
    HasDerivAt (fun s : ℝ => fderiv ℝ F (x+s • p) p) (second F x p p) 0 :=
  fixed_second (show ContDiff ℝ 2 F by simpa using contDiff_infty.mp h 2) x p p

lemma add (h : Jet x F a t) (g : Jet x G b l) : Jet x (fun y => F y + G y) (a+b) (t+l) := by
  have hs := h.smooth.add g.smooth
  have hd (x p : V) : fderiv ℝ (fun y => F y + G y) x p = fderiv ℝ F x p + fderiv ℝ G x p :=
    (deriv hs p x).unique ((deriv h.smooth p x).add (deriv g.smooth p x))
  refine ⟨hs,fun p => by rw [hd,h.grad,g.grad,inner_add_left],?_⟩
  rw [← h.tr,← g.tr,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  apply (rule hs _ x).unique
  simp_rw [hd]
  exact (rule h.smooth _ x).add (rule g.smooth _ x)

lemma prod (h : Jet x F a t) (g : Jet x G b l) :
    Jet x (fun y => F y * G y) (G x • a + F x • b) (t*G x + F x*l + 2*⟪a,b⟫) := by
  have hs := h.smooth.mul g.smooth
  have hd (x p : V) : fderiv ℝ (fun y => F y * G y) x p =
      fderiv ℝ F x p * G x + F x * fderiv ℝ G x p := by
    simpa using (deriv hs p x).unique ((deriv h.smooth p x).mul (deriv g.smooth p x))
  refine ⟨hs,fun p => ?_,?_⟩
  · rw [hd,h.grad,g.grad,inner_add_left,real_inner_smul_left,real_inner_smul_left,mul_comm (G x)]
  rw [← h.tr,← g.tr,← (stdOrthonormalBasis ℝ V).sum_inner_mul_inner a b,sum_mul,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  let p := stdOrthonormalBasis ℝ V i
  apply (rule hs p x).unique
  simp_rw [hd]
  convert! ((rule h.smooth p x).mul (deriv g.smooth p x)).add
    ((deriv h.smooth p x).mul (rule g.smooth p x)) using 1
  simp only [zero_smul,add_zero,h.grad,g.grad,real_inner_comm b p,p]
  ring

end Jet


def angle (a x : V) := π * ⟪a,x⟫

def coordinate (a : V) (t : ℝ) (x : V) := cos (t*angle a x)

lemma coordinate_jet (x a : V) (t : ℝ) :
    Jet x (coordinate a t) (-(π*t*sin (t*angle a x)) • a)
      (-(π*t)^2 * coordinate a t x * ‖a‖^2) := by
  have ha : ContDiff ℝ ∞ (coordinate a t) :=
    (contDiff_const.mul (contDiff_const.mul (innerSL ℝ a).contDiff)).cos
  have he (x p : V) : HasDerivAt (fun s : ℝ => t*angle a (x+s • p)) (t*(π*⟪a,p⟫)) 0 := by
    simp only [angle,inner_add_right,real_inner_smul_right]
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const ⟪a,p⟫).const_add ⟪a,x⟫).const_mul π
      |>.const_mul t
  have hd (x p : V) : fderiv ℝ (coordinate a t) x p =
      -(π*t*sin (t*angle a x)) * ⟪a,p⟫ := by
    apply (Jet.deriv ha p x).unique
    convert! (he x p).cos using 1
    simp only [zero_smul,add_zero]
    ring
  refine ⟨ha,fun p => (hd _ _).trans (real_inner_smul_left ..).symm,?_⟩
  rw [← (stdOrthonormalBasis ℝ V).sum_sq_inner_right a,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  let p := stdOrthonormalBasis ℝ V i
  apply (Jet.rule ha p x).unique
  simp_rw [hd]
  convert! (((he x p).sin.const_mul (π*t)).neg).mul_const ⟪a,p⟫ using 1
  simp only [zero_smul,add_zero,coordinate,real_inner_comm a p,p]
  ring
end
end PolarHeat.ClassicalType.Band
