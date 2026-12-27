/-
Derivatives along real one-parameter subgroups. A global upper bound
on the second derivative follows from the convolution inequality
and a scalar test at a maximum.
-/
import CommonRay.Adapt
import CommonRay.Dyadic

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

variable {t : ℝ} {X : Mat n}

def velocity (hn : 0 < n) (X : Mat n) (t : ℝ) (g : SU n) :=
  (diff (field hn t) X g.val).re

def bending (hn : 0 < n) (X : Mat n) (t : ℝ) (g : SU n) :=
  (square (field hn t) g.val X).re

theorem first (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (g : SU n) (r : ℝ) :
    HasDerivAt (fun s => density t (g * ray X hX.path s))
      (velocity hn X t (g * ray X hX.path r)) r := by
  have hd := re_deriv (along_diff (extend hn ht).smooth X g.val r)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (congrArg Complex.re (field_value hn ht (g * ray X hX.path s))).symm

theorem second (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (g : SU n) (r : ℝ) :
    HasDerivAt (fun s => velocity hn X t (g * ray X hX.path s))
      (bending hn X t (g * ray X hX.path r)) r :=
  re_deriv (along_square (extend hn ht).smooth X g.val r)

theorem ray_start (hX : PathInGroup X) : ray X hX 0 = 1 :=
  Subtype.ext (by change NormedSpace.exp ((0:ℝ) • X) = 1; rw [zero_smul,NormedSpace.exp_zero])

theorem ray_product (hX : PathInGroup X) (r s : ℝ) :
    ray X hX (r+s) = ray X hX r * ray X hX s := by
  apply Subtype.ext
  change NormedSpace.exp ((r+s) • X) = NormedSpace.exp (r • X) * NormedSpace.exp (s • X)
  rw [add_smul,Matrix.exp_add_of_commute _ _ ((Commute.refl X).smul_left r |>.smul_right s)]

theorem ray_neg (hX : PathInGroup X) (r : ℝ) : ray X hX (-r) = (ray X hX r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← ray_product,neg_add_cancel,ray_start]

theorem peak_bending (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) :
    bending hn X t 1 ≤ 0 := by
  have hm : IsLocalMax (fun s => density t (1 * ray X hX.path s)) 0 := by
    refine Eventually.of_forall fun s => ?_
    simp only [ray_start,one_mul]
    exact at_identity hn ht _
  have hh := (Parabolic.curvature hm (first hn ht hX 1) (second hn ht hX 1 0)).2
  rwa [ray_start,one_mul] at hh

theorem bending_upper (hn : 0 < n) (ht : 0 < t) (hX : Tangent X) (g : SU n) :
    bending hn X t g ≤ -bending hn X t 1 := by
  let f := fun s => density t (g * ray X hX.path s) + density t (g * ray X hX.path (-s)) +
    2 * density t (1 * ray X hX.path s)
  let v := fun s => velocity hn X t (g * ray X hX.path s) +
    velocity hn X t (g * ray X hX.path (-s)) * (-1) + 2 * velocity hn X t (1 * ray X hX.path s)
  have hm : IsLocalMax f 0 := by
    refine Eventually.of_forall fun s => ?_
    simp only [f,ray_start,one_mul,mul_one,ray_neg,inv_one]
    linarith [differences hn ht g (ray X hX.path s)]
  have hf (s : ℝ) : HasDerivAt f (v s) s :=
    ((first hn ht hX g s).add ((first hn ht hX g (-s)).comp s (hasDerivAt_id' s).neg)).add
      ((first hn ht hX 1 s).const_mul 2)
  have hv := ((second hn ht hX g 0).add
    (((second hn ht hX g (-0)).comp 0 (hasDerivAt_id' (0:ℝ)).neg).mul_const (-1))).add
      ((second hn ht hX 1 0).const_mul 2)
  have hh := (Parabolic.curvature hm hf hv).2
  simp only [neg_zero,ray_start,mul_one] at hh
  linarith

end
end HeatKernel.FirstFoot.CommonRay
