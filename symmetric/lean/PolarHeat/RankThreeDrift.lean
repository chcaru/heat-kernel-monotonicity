/-
Radial drift in three axes, with no multiplicity specialization.
-/
import PolarHeat.ScaledJet
import PolarHeat.SignedSupport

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


def mix (x y u v : ℝ) := cot (x-y)*(u-v) + cot (x+y)*(u+v)

def drift (m s x y z u v w : ℝ) :=
  s*(cot x*u+cot y*v+cot z*w) + m*(mix x y u v+mix x z u w+mix y z v w)

structure Polar (r m s : ℝ) (a b c : V) (R : ι → Factor V) : Prop extends Axes r a b c where
  short : 0 < s
  middle : 0 < m
  measure : ∀ g : V → ℝ, Function.Even g → mass R g =
    s*(g a+g b+g c) + m*(pair g a b+pair g a c+pair g b c)

omit [FiniteDimensional ℝ V] in
lemma polar {f : Fin 3 → V} (h : Family (n := 2) r s 0 m f R) :
    Polar r m s (rescale r (f 0)) (rescale r (f 1)) (rescale r (f 2)) R := by
  have he (i j) : ⟪rescale r (f i),rescale r (f j)⟫ =
      if i = j then 1/r else 0 := by
    conv_lhs => rhs;rw [rescale]
    rw [real_inner_smul_right,h.dual]
    split <;> simp
  refine ⟨⟨h.positive,by rw [he];simp,by rw [he];simp,by rw [he];simp,by rw [he];simp,
    by rw [he];simp,by rw [he];simp⟩,(h.small le_rfl).resolve_right (lt_irrefl _),h.middle,?_⟩
  intro g hg
  rw [h.rows g hg]
  simp [Fin.sum_univ_succ]
  rw [pair_swap hg (rescale r (f 0)) (rescale r (f 1)),
    pair_swap hg (rescale r (f 0)) (rescale r (f 2)),
    pair_swap hg (rescale r (f 1)) (rescale r (f 2))]
  ring

def wallTerm (F : V → ℝ) (x p : V) := π * cot (angle p x) * fderiv ℝ F x p

omit [FiniteDimensional ℝ V] in
lemma evenTerm (F : V → ℝ) (x) : Function.Even (wallTerm F x) := by
  intro p
  simp [wallTerm,angle,cot_eq_cos_div_sin,div_neg]

lemma DataAt.values (h : DataAt r a b c x F u v w t) (q : Axes r a b c) :
    fderiv ℝ F x a = -(π/r)*u ∧ fderiv ℝ F x b = -(π/r)*v ∧
      fderiv ℝ F x c = -(π/r)*w := by
  unfold DataAt at h
  simp only [h.grad,gradient,inner_add_left,real_inner_smul_left,q.aa,q.bb,q.cc,q.ab,q.ac,q.bc,
    real_inner_comm a b,real_inner_comm a c,real_inner_comm b c]
  constructor;ring
  constructor <;> ring

omit [FiniteDimensional ℝ V] in
lemma at_pair (ha : fderiv ℝ F x a = -(π/r)*u) (hb : fderiv ℝ F x b = -(π/r)*v) :
    pair (wallTerm F x) a b = -(π^2/r)*mix (angle a x) (angle b x) u v := by
  simp only [pair,wallTerm,angle,inner_sub_left,inner_add_left,mul_sub,mul_add,map_sub,
    map_add,ha,hb,mix]
  ring

lemma DataAt.radial (h : DataAt r a b c x F u v w t) (q : Polar r m s a b c R) :
    radialOp R F x =
      -(π^2/r)*(t + drift m s (angle a x) (angle b x) (angle c x) u v w) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.values q.toAxes
  have he : (∑ i,(R i).m*π*cot ((R i).phase x)*fderiv ℝ F x (R i).a) =
      mass R (wallTerm F x) := by
    apply sum_congr rfl
    intro i _
    unfold wallTerm angle Factor.phase;ring
  unfold DataAt at h
  rw [radialOp,h.tr,he,q.measure _ (evenTerm _ _),at_pair h₁ h₂,at_pair h₁ h₃,at_pair h₂ h₃]
  simp only [wallTerm,drift,h₁,h₂,h₃]
  ring
end
end PolarHeat.ClassicalType.Band
