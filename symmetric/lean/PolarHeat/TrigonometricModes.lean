/-
Three elementary symmetric polynomials and the spin product, with differentials and traces.
-/
import PolarHeat.TripleTangents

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


def vector (a b c x : V) := sig (angle a x) (angle b x) (angle c x)
def minor (a b c x : V) := tau (angle a x) (angle b x) (angle c x)
def triple (a b c x : V) := top (angle a x) (angle b x) (angle c x)
def product (a b c x : V) := spin (angle a x) (angle b x) (angle c x)

namespace Axes
variable (h : Axes r a b c)
include h

lemma vector_jet (x : V) :
    DataAt r a b c x (vector a b c)
      (Y (angle a x))
      (Y (angle b x))
      (Y (angle c x))
      (4*vector a b c x) := by
  convert! ((h.first x 2).add (h.middle x 2)).add (h.last x 2) using 1 <;>
    simp only [vector,sig,Y,Z] <;> ring

lemma minor_jet (x : V) :
    DataAt r a b c x (minor a b c)
      (Y (angle a x)*Z (angle b x)+Y (angle a x)*Z (angle c x))
      (Y (angle b x)*Z (angle a x)+Y (angle b x)*Z (angle c x))
      (Y (angle c x)*Z (angle a x)+Y (angle c x)*Z (angle b x))
      (8*minor a b c x) := by
  convert! (((h.first x 2).mul (h.middle x 2) h).add ((h.first x 2).mul (h.last x 2) h)).add
    ((h.middle x 2).mul (h.last x 2) h) using 1 <;>
    simp only [coordinate,minor,tau,Y,Z] <;> ring

lemma triple_jet (x : V) :
    DataAt r a b c x (triple a b c)
      (Y (angle a x)*Z (angle b x)*Z (angle c x))
      (Y (angle b x)*Z (angle a x)*Z (angle c x))
      (Y (angle c x)*Z (angle a x)*Z (angle b x))
      (12*triple a b c x) := by
  convert! ((h.first x 2).mul (h.middle x 2) h).mul (h.last x 2) h using 1 <;>
    simp only [coordinate,triple,top,Y,Z] <;> ring

lemma product_jet (x : V) :
    DataAt r a b c x (product a b c)
      (sin (angle a x)*cos (angle b x)*cos (angle c x))
      (sin (angle b x)*cos (angle a x)*cos (angle c x))
      (sin (angle c x)*cos (angle a x)*cos (angle b x))
      (3*product a b c x) := by
  convert! ((h.first x 1).mul (h.middle x 1) h).mul (h.last x 1) h using 1 <;>
    first | (ext1 y;simp [coordinate,product,spin]) |
      (simp only [coordinate,product,spin,one_mul];ring)

end Axes
end
end PolarHeat.ClassicalType.Band
