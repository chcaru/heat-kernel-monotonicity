/-
Vanishing of the full left-trivialized differential, with conjugacy and inversion.
-/
import ClassicalGroups.CoordinatesThree

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks

variable {t x y a b : ℝ} {F G U V E : Scalar}

open Transitions Geometric

local instance rat3 : NormedAlgebra ℚ (Mat 3) := NormedAlgebra.restrictScalars ℚ ℂ _

variable {P Q : SU 3} {X : Mat 3}

def stationary (t : ℝ) (P : SU 3) : Prop :=
  ∀ X : Mat 3, Tangent X → fderiv ℝ (space (by decide) t P) 0 X = 0

theorem orbit.symm (h : orbit P Q) : orbit Q P := by
  obtain ⟨U,hU⟩ := h
  refine ⟨star U,?_⟩
  change Q.val * star U.val = star U.val * P.val
  calc
    _ = star U.val * (U.val * Q.val) * star U.val := by
      rw [← mul_assoc,Unitary.coe_star_mul_self,one_mul]
    _ = _ := by rw [← hU,mul_assoc,mul_assoc P.val,U.property.2,mul_one]

theorem orbit.scalar {z : ℂ} (h : orbit P Q) (he : Q.val = z • (1:Mat 3)) : P = Q := by
  obtain ⟨U,hU⟩ := h
  apply Subtype.ext
  calc
    _ = P.val * U.val * star U.val := by rw [mul_assoc,U.property.2,mul_one]
    _ = _ := by rw [hU,he,mul_smul_comm,mul_one,smul_mul_assoc,U.property.2]

theorem tangent_conj (U : unitary (Mat 3)) (hx : Tangent X) :
    Tangent (U.val * X * star U.val) := by
  refine ⟨?_,by rw [trace_conj,hx.2]⟩
  rw [star_mul,star_mul,star_star,hx.1,neg_mul,mul_neg,mul_assoc]

theorem space_transfer (U : unitary (Mat 3)) (h : P.val * U.val = U.val * Q.val)
    (t : ℝ) (X : Mat 3) (r : ℝ) :
    space (by decide) t P (r • (U.val * X * star U.val)) = space (by decide) t Q (r • X) := by
  have hs : SemiconjBy U.val (r • X) (r • (U.val * X * star U.val)) := by
    change U.val * _ = _ * U.val
    rw [mul_smul_comm,smul_mul_assoc,mul_assoc _ (star U.val),U.property.1,mul_one]
  unfold space
  apply congrArg Complex.re
  apply field_conj _ t U
  rw [mul_assoc,← hs.exp_right.eq,← mul_assoc,h,mul_assoc]

theorem stationary.transfer (ht : 0 < t) (hs : stationary t P) (h : orbit P Q) :
    stationary t Q := by
  obtain ⟨U,hU⟩ := h
  intro X hx
  have hP := line_zero (space_smooth (by decide) ht P) (U.val * X * star U.val)
  simp_rw [space_transfer U hU,hs _ (tangent_conj U hx)] at hP
  exact (line_zero (space_smooth (by decide) ht Q) X).unique hP

theorem ray_reverse (hx : Tangent X) (r : ℝ) :
    ray X hx.path (-r) = (ray X hx.path r)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change NormedSpace.exp ((-r) • X) * NormedSpace.exp (r • X) = 1
  rw [neg_smul,← NormedSpace.exp_add_of_commute (Commute.refl (r • X)).neg_left,
    neg_add_cancel,NormedSpace.exp_zero]

theorem at_involution (ht : 0 < t) (he : P*P = 1) : stationary t P := by
  intro X hx
  have hd := line_zero (space_smooth (by decide) ht P) X
  rw [← hd.deriv]
  apply zero_even hd.differentiableAt
  intro r
  rw [space_ray _ ht P hx,space_ray _ ht P hx,ray_reverse hx,
    ← MatrixHeat.inversion (by decide) ht (P * ray X hx.path r),
    mul_inv_rev,← eq_inv_of_mul_eq_one_left he]
  apply density_conjugate (by decide) ht _ _ ⟨P.val,(Matrix.mem_specialUnitaryGroup_iff.mp P.property).1⟩
  exact (mul_assoc P.val (ray X hx.path r)⁻¹.val P.val)
end
end HeatKernel.FirstFoot.Triangle
