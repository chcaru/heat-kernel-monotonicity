/-
A twelve-term average of signed permutations, preserving the full tied layer.
-/
import PolarHeat.TieBalance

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


lemma neg_reflect (a : V) : Harmonic.reflect (-a) = Harmonic.reflect a := by
  ext1 x
  simp [Harmonic.reflect,Mirror.linear_eq,inner_neg_left,neg_div,sub_eq_add_neg]

def rot (a b c x : V) := Harmonic.reflect (b-c) (Harmonic.reflect (a-b) x)

def signs (a b c : V) (F : V → ℝ) (x : V) := F x + F (Harmonic.reflect a x) +
  F (Harmonic.reflect b x) + F (Harmonic.reflect c x)

def sumOrbit (a b c : V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun F x := signs a b c F x + signs a b c F (rot a b c x) +
    signs a b c F (rot a b c (rot a b c x))
  map_add' F G := by ext1 x;simp only [signs,Pi.add_apply];ring
  map_smul' t F := by ext1 x;simp only [signs,Pi.smul_apply,smul_eq_mul,RingHom.id_apply];ring

lemma sum_apply (a b c x : V) (F : V → ℝ) : sumOrbit a b c F x =
    signs a b c F x + signs a b c F (rot a b c x) +
      signs a b c F (rot a b c (rot a b c x)) := rfl

lemma Polar.invariant (q : Polar r m s a b c R) (h : A.Symmetric R) :
    sumOrbit a b c A.poly = (12:ℝ) • A.poly := by
  obtain ⟨ha,hb,hc,⟨hab,_⟩,_,⟨hbc,_⟩⟩ := q.support (P := fun u => A.Symmetry (Harmonic.reflect u))
    (fun v => by rw [neg_reflect]) h
  unfold Packet.Symmetry at ha hb hc hab hbc
  ext1 x
  simp only [sum_apply,signs,rot,ha,hb,hc,hbc,hab,Pi.smul_apply,smul_eq_mul]
  ring

lemma move (x a b : V) : angle b (Harmonic.reflect a x) = angle (Harmonic.reflect a b) x := by
  unfold angle
  conv_rhs => rw [← (Harmonic.reflect a).inner_map_map]
  simp only [Harmonic.reflect,Mirror.invol]

lemma self (x a : V) : angle a (Harmonic.reflect a x) = -angle a x := by
  have he : Harmonic.reflect a a = -a :=
    mirror_swap (c := 1/2) (by norm_num) (by dsimp;module) (by simp)
  rw [move,he,angle,angle,inner_neg_left,mul_neg]

lemma fixed (x : V) (h : ⟪a,b⟫ = 0) : angle b (Harmonic.reflect a x) = angle b x := by
  rw [move,show Harmonic.reflect a b = b from mirror_fixes h]

lemma Axes.rotate (q : Axes r a b c) (x : V) :
    angle a (rot a b c x) = angle b x ∧ angle b (rot a b c x) = angle c x ∧
      angle c (rot a b c x) = angle a x := by
  have hab : Harmonic.reflect (a-b) a = b :=
    mirror_swap (c := 1) one_ne_zero (by simp)
      (by rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,q.aa,q.bb])
  have hbc : Harmonic.reflect (b-c) b = c :=
    mirror_swap (c := 1) one_ne_zero (by simp)
      (by rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,q.bb,q.cc])
  have hb : Harmonic.reflect (b-c) c = b :=
    (congrArg (Harmonic.reflect (b-c)) hbc.symm).trans (Mirror.invol ..)
  have ha : Harmonic.reflect (a-b) b = a :=
    (congrArg (Harmonic.reflect (a-b)) hab.symm).trans (Mirror.invol ..)
  have he : Harmonic.reflect (b-c) a = a :=
    mirror_fixes (by dsimp;rw [inner_sub_left,real_inner_comm a b,real_inner_comm a c,q.ab,q.ac,sub_zero])
  have hf : Harmonic.reflect (a-b) c = c :=
    mirror_fixes (by dsimp;rw [inner_sub_left,q.ac,q.bc,sub_zero])
  simp only [rot,move,he,hf,hab,hbc,hb,ha,and_self]
end
end PolarHeat.ClassicalType.Band
