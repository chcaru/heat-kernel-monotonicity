/-
Three scaled coordinates for the tie calculation.
-/
import PolarHeat.JetRules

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


structure Axes (r : ℝ) (a b c : V) : Prop where
  pos : 0 < r
  aa : ⟪a,a⟫ = 1/r
  bb : ⟪b,b⟫ = 1/r
  cc : ⟪c,c⟫ = 1/r
  ab : ⟪a,b⟫ = 0
  ac : ⟪a,c⟫ = 0
  bc : ⟪b,c⟫ = 0

def gradient (a b c : V) (u v w : ℝ) := -π • (u • a + v • b + w • c)
def DataAt (r : ℝ) (a b c x : V) (F : V → ℝ) (u v w t : ℝ) :=
  Jet x F (gradient a b c u v w) (-(π^2/r)*t)

omit [FiniteDimensional ℝ V] in
lemma Axes.dot (h : Axes r a b c) (u v w i j k : ℝ) :
    ⟪gradient a b c u v w,gradient a b c i j k⟫ =
      π^2/r*(u*i+v*j+w*k) := by
  simp only [gradient,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    h.aa,h.bb,h.cc,h.ab,h.ac,h.bc,real_inner_comm a b,real_inner_comm a c,real_inner_comm b c]
  ring

lemma DataAt.add (h : DataAt r a b c x F u v w t) (g : DataAt r a b c x G i j k l) :
    DataAt r a b c x (fun y => F y + G y) (u+i) (v+j) (w+k) (t+l) := by
  unfold DataAt at *
  convert! h.add g using 1
  · unfold gradient;module
  ring

lemma DataAt.mul (h : DataAt r a b c x F u v w t) (g : DataAt r a b c x G i j k l)
    (q : Axes r a b c) :
    DataAt r a b c x (fun y => F y * G y) (u*G x + i*F x) (v*G x + j*F x) (w*G x + k*F x)
      (t*G x+l*F x-2*(u*i+v*j+w*k)) := by
  unfold DataAt at *
  convert! h.prod g using 1
  · unfold gradient;module
  rw [q.dot];ring

namespace Axes
variable (q : Axes r a b c)
include q

lemma first (x : V) (t : ℝ) :
    DataAt r a b c x (coordinate a t) (t*sin (t*angle a x)) 0 0 (t^2*cos (t*angle a x)) := by
  unfold DataAt
  convert! coordinate_jet x a t using 1
  · unfold gradient;module
  rw [← real_inner_self_eq_norm_sq,q.aa,coordinate];ring

lemma middle (x : V) (t : ℝ) :
    DataAt r a b c x (coordinate b t) 0 (t*sin (t*angle b x)) 0 (t^2*cos (t*angle b x)) := by
  unfold DataAt
  convert! coordinate_jet x b t using 1
  · unfold gradient;module
  rw [← real_inner_self_eq_norm_sq,q.bb,coordinate];ring

lemma last (x : V) (t : ℝ) :
    DataAt r a b c x (coordinate c t) 0 0 (t*sin (t*angle c x)) (t^2*cos (t*angle c x)) := by
  unfold DataAt
  convert! coordinate_jet x c t using 1
  · unfold gradient;module
  rw [← real_inner_self_eq_norm_sq,q.cc,coordinate];ring

end Axes
end
end PolarHeat.ClassicalType.Band
