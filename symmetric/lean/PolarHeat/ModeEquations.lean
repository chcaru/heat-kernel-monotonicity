/-
Calculation of the signed radial operator on the four modes, a square and the mixed product.
-/
import PolarHeat.TrigonometricModes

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


lemma DataAt.cross (h : DataAt r a b c x F u v w t) (g : DataAt r a b c x G i j k l)
    (q : Polar r m s a b c R) :
    radialOp R (fun y => F y * G y) x = radialOp R F x * G x + radialOp R G x * F x +
      (π^2/r)*2*(u*i+v*j+w*k) := by
  rw [(h.mul g q.toAxes).radial q,linear,h.radial q,g.radial q]
  ring

lemma y_sq (x : ℝ) : Y x * Y x = 4*(1-Z x ^ 2) := by
  unfold Z Y
  linear_combination 4 * sin_sq_add_cos_sq (2*x)

lemma y_sin (x : ℝ) : Y x * sin x = 2*(1-Z x)*cos x := by
  rw [Y,sin_two_mul,Z,cos_two_mul]
  linear_combination 4 * cos x * sin_sq_add_cos_sq x

namespace Polar
variable (q : Polar r m s a b c R)
include q

lemma vector_op (hx : Free R x) :
    radialOp R (vector a b c) x =
      -(π^2/r)*((4+2*s+8*m)*vector a b c x + 6*s) := by
  rw [(q.vector_jet x).radial q,one_drift (q.safe hx)]
  simp only [vector,mul_add]
  ring

lemma minor_op (hx : Free R x) :
    radialOp R (minor a b c) x =
      -(π^2/r)*((8+4*s+12*m)*minor a b c x + 4*s*vector a b c x + 12*m) := by
  rw [(q.minor_jet x).radial q,two_drift (q.safe hx)]
  simp only [minor,vector,mul_add]
  ring

lemma triple_op (hx : Free R x) :
    radialOp R (triple a b c) x =
      -(π^2/r)*((12+6*s+12*m)*triple a b c x+2*s*minor a b c x+4*m*vector a b c x) := by
  rw [(q.triple_jet x).radial q,three_drift (q.safe hx)]
  simp only [triple,vector,minor,mul_add]
  ring

lemma product_op (hx : Free R x) :
    radialOp R (product a b c) x =
      -(π^2/r)*((3+3*s+6*m)*product a b c x) := by
  rw [(q.product_jet x).radial q,spin_drift (q.safe hx)]
  simp only [product,mul_add]
  ring

lemma square_op (hx : Free R x) :
    radialOp R (fun y => vector a b c y * vector a b c y) x =
      -(π^2/r)*((16+4*s+16*m)*(vector a b c x * vector a b c x)+
        12*s*vector a b c x-24-16*minor a b c x) := by
  rw [(q.vector_jet x).cross (q.vector_jet x) q,q.vector_op hx,y_sq,y_sq,y_sq]
  simp only [vector,minor,sig,tau]
  ring

lemma mixed_op (hx : Free R x) :
    radialOp R (fun y => vector a b c y * product a b c y) x =
      -(π^2/r)*((11+5*s+14*m)*(vector a b c x * product a b c x)+(6*s-12)*product a b c x) := by
  rw [(q.vector_jet x).cross (q.product_jet x) q,q.vector_op hx,q.product_op hx]
  simp only [← mul_assoc,y_sin,product,vector,sig,spin]
  ring

end Polar
end
end PolarHeat.ClassicalType.Band
