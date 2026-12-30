/-
The normal derivative of any smooth periodic Weyl invariant vanishes at every affine reflection wall.
-/
import PolarHeat.IncidentRoots
import PolarHeat.WeylAction
import PolarHeat.RotateHeat

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Stratum
variable {f g : V → ℝ}

/-- Smooth periodic functions invariant under the finite Weyl group. -/
structure SmoothFlat (R : ι → Factor V) (L : Submodule ℤ V) (f : V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  periodic : Periodic L f
  invariant : ∀ k : group R, ∀ y, f (k.val y) = f y

lemma d_period (hf : ContDiff ℝ ∞ f) (hp : Periodic L f) (v : V) : Periodic L (D v f) := by
  intro x z hz
  have h (t : ℝ) : f (x-z + t • v) = f (x+t • v) := by rw [sub_add_eq_add_sub,hp _ z hz]
  have hd := fixed_line (hf.differentiable (by simp) (x-z)) v
  simp_rw [h] at hd
  exact hd.unique (fixed_line (hf.differentiable (by simp) _) v)

lemma SmoothFlat.wall (h : SmoothFlat R L f) (p : CentralForm R L)
    (i : ι) (hx : (R i).Singular x) : D (R i).a f x = 0 := by
  let a := (R i).a
  have he : f ∘ bounce a = f := funext (h.invariant (generator R i))
  have ht := rotate_gradient (bounce a) (h.smooth.differentiable (by simp)) x a
  rw [he,bounce_self,map_neg] at ht
  have hb := d_period h.smooth h.periodic a x _ (bounce_period p hx)
  rw [sub_sub_cancel] at hb
  change D a f x = -D a f (bounce a x) at ht
  rw [show D a f (bounce a x) = _ from hb] at ht
  exact eq_zero_of_neg_eq ht.symm
end
end PolarHeat.Harmonic
