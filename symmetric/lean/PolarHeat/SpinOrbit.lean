/-
The sign average of any half-coordinate wave is the cosine product.
-/
import PolarHeat.AxisOrbit

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Band
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Harmonic
open scoped ContDiff

variable {a b c x y z : V} {u v w t r m s : ℝ} {A : Packet V}
    {ι : Type} [Fintype ι] {R : ι → Factor V} {f : Fin 3 → V}


lemma four (x y z : ℝ) :
    cos (x+y+z)+cos (-x+y+z)+cos (x+ -y+z)+cos (x+y+ -z) =
      4*cos x*cos y*cos z := by
  simp only [cos_add,cos_neg,sin_add,sin_neg]
  ring

lemma spin_wave (h : Chart (n := 2) r f) (v x : V) :
    2*π*⟪v,x⟫ = 2*⟪v,f 0⟫*angle (rescale r (f 0)) x +
    2*⟪v,f 1⟫*angle (rescale r (f 1)) x + 2*⟪v,f 2⟫*angle (rescale r (f 2)) x := by
  rw [h.pairing v x,Fin.sum_univ_three,real_inner_comm (f 0),real_inner_comm (f 1),
    real_inner_comm (f 2),h.value v,h.value v,h.value v]
  unfold angle entry
  ring

lemma cosine (h : |u| = 1/2) (x : ℝ) : cos (2*u*x) = cos x := by
  rcases eq_or_eq_neg_of_abs_eq h with rfl|rfl <;> norm_num

lemma half_average (q : Axes r a b c) (v : V)
    (he : ∀ x, 2*π*⟪v,x⟫ = 2*u*angle a x+2*w*angle b x+2*t*angle c x)
    (hu : |u| = 1/2) (hw : |w| = 1/2) (ht : |t| = 1/2) (x : V) :
    signs a b c (Harmonic.wave v) x = 4*product a b c x := by
  have hba := (real_inner_comm a b).trans q.ab
  have hca := (real_inner_comm a c).trans q.ac
  have hcb := (real_inner_comm b c).trans q.bc
  simp only [signs,Harmonic.wave,he,self,fixed x q.ab,fixed x q.bc,fixed x q.ac,
    fixed x hba,fixed x hca,fixed x hcb,mul_neg,four,cosine hu,cosine hw,cosine ht]
  unfold product spin;ring

lemma half_orbit (q : Axes r a b c) (v : V)
    (he : ∀ x, 2*π*⟪v,x⟫ = 2*u*angle a x+2*w*angle b x+2*t*angle c x)
    (hu : |u| = 1/2) (hw : |w| = 1/2) (ht : |t| = 1/2) :
    sumOrbit a b c (Harmonic.wave v) = (12:ℝ) • product a b c := by
  ext1 x
  simp only [sum_apply,half_average q _ he hu hw ht,Pi.smul_apply,smul_eq_mul,product,spin,
    (q.rotate _).1,(q.rotate _).2.1,(q.rotate _).2.2]
  ring
end
end PolarHeat.ClassicalType.Band
