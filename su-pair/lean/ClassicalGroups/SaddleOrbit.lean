/-
Transport of the normal decomposition and the Hessian radical along the conjugacy orbit.
-/
import ClassicalGroups.SaddleForm

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

variable {U : unitary (Mat 3)}

def ad (U : unitary (Mat 3)) : Mat 3 →ₗ[ℝ] Mat 3 where
  toFun X := U.val * X * star U.val
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' c X := by rw [mul_smul_comm,smul_mul_assoc]; rfl

theorem ad_eq (U : unitary (Mat 3)) (X : Mat 3) : ad U X = U.val * X * star U.val := rfl

theorem back (U : unitary (Mat 3)) (X : Mat 3) : ad (star U) (ad U X) = X := by
  change star U.val * (U.val * X * star U.val) * star (star U.val) = X
  rw [star_star,← mul_assoc,← mul_assoc,Unitary.coe_star_mul_self,one_mul,
    mul_assoc,Unitary.coe_star_mul_self,mul_one]

theorem forth (U : unitary (Mat 3)) (X : Mat 3) : ad U (ad (star U) X) = X := by
  simpa only [star_star] using back (star U) X

theorem from_ad (U : unitary (Mat 3)) (X : Mat 3) : ad U X * U.val = U.val * X := by
  rw [ad_eq,mul_assoc,Unitary.coe_star_mul_self,mul_one]

theorem orbit_square (h : orbit P P0) : P*P = 1 := by
  obtain ⟨U,hU⟩ := h
  apply Subtype.ext
  change P.val * P.val = 1
  have hp : P0.val * P0.val = 1 := congrArg Subtype.val square
  calc
    _ = P.val * (P.val * U.val) * star U.val := by
      rw [mul_assoc,mul_assoc,U.property.2,mul_one]
    _ = _ := by rw [hU,← mul_assoc,hU,mul_assoc U.val P0.val P0.val,hp,mul_one,U.property.2]

theorem pull (U : unitary (Mat 3)) (X : Mat 3) :
    X * U.val = U.val * ad (star U) X := by
  rw [← from_ad,forth]

theorem off_iff (h : P.val * U.val = U.val * Q.val) (X : Mat 3) :
    off P X ↔ off Q (ad (star U) X) := by
  have he (X Y : Mat 3) : X = Y ↔ X * U.val = Y * U.val := by
    refine ⟨fun h => congrArg (· * U.val) h,fun g => ?_⟩
    have hh := congrArg (· * star U.val) g
    simpa only [mul_assoc,U.property.2,mul_one] using hh
  have hf (X Y : Mat 3) : X = Y ↔ U.val * X = U.val * Y := by
    refine ⟨fun h => congrArg _ h,fun g => ?_⟩
    have hh := congrArg (star U.val * ·) g
    simpa only [← mul_assoc,U.property.1,one_mul] using hh
  rw [off,off,he,← map_neg,hf (ad (star U) X * Q.val),mul_assoc,h,← mul_assoc,
    pull U X,mul_assoc,mul_assoc P.val,pull U (-X),← mul_assoc P.val,h,mul_assoc]

theorem orbit_radical (ht : 0 < t) (hm : orbit P P0) (hx : Tangent X) :
    radical t P X ↔ off P X := by
  obtain ⟨U,hU⟩ := hm
  rw [off_iff hU,← middle_radical ht (X:=ad (star U) X) (tangent_conj (star U) hx)]
  constructor
  · intro hr
    refine ⟨tangent_conj _ hx,fun Y hy => ?_⟩
    rw [← transport ht hU (pull U X) (from_ad U Y)]
    exact hr.2 _ (tangent_conj U hy)
  intro hr
  refine ⟨hx,fun Y hy => ?_⟩
  rw [transport ht hU (pull U X) (pull U Y)]
  exact hr.2 _ (tangent_conj _ hy)
end
end HeatKernel.FirstFoot.Triangle
