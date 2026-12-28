/-
Intertwining the two-jet at any matrix, including singular conjugacy classes.
-/
import ClassicalGroups.MiddleAxes

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

local instance ratH : NormedAlgebra ℚ (Mat 3) := NormedAlgebra.restrictScalars ℚ ℂ _

variable {U : unitary (Mat 3)} {R S : Mat 3}

theorem diag_transport (ht : 0 < t) (h : P.val * U.val = U.val * Q.val)
    (he : X * U.val = U.val * R) : H t P X X = H t Q R R := by
  have hh (r : ℝ) : space (by decide) t P (r • X) = space (by decide) t Q (r • R) := by
    unfold space
    apply congrArg Complex.re
    apply Transitions.field_conj _ t U
    have hs : SemiconjBy U.val (r • R) (r • X) := by
      change U.val * _ = _ * U.val
      rw [mul_smul_comm,smul_mul_assoc,he]
    rw [mul_assoc,← hs.exp_right.eq,← mul_assoc,h,mul_assoc]
  rw [H,H,← second_line (space_smooth _ ht _),← second_line (space_smooth _ ht _)]
  simp_rw [hh]

theorem transport (ht : 0 < t) (h : P.val * U.val = U.val * Q.val)
    (he : X * U.val = U.val * R) (hf : Y * U.val = U.val * S) :
    H t P X Y = H t Q R S := by
  have hh := diag_transport ht h (show (X+Y) * U.val = U.val * (R+S) by
    rw [add_mul,he,hf,mul_add])
  simp only [map_add,_root_.add_apply,H_sym ht P Y X,H_sym ht Q S R,diag_transport ht h he,
    diag_transport ht h hf] at hh
  linarith

theorem mix_one (ht : 0 < t) (h : P.val * U.val = U.val * P.val)
    (he : X * U.val = U.val * X) (hf : Y * U.val = U.val * (-Y)) :
    H t P X Y = 0 := by
  have hh := transport ht h he hf
  rw [map_neg] at hh
  linarith

def off (P : SU 3) (X : Mat 3) := X * P.val = P.val * (-X)

def centralizes (P : SU 3) (X : Mat 3) := X * P.val = P.val * X

theorem mixed (ht : 0 < t) (hx : centralizes P X) (hy : off P Y) :
    H t P X Y = 0 :=
  mix_one (U := ⟨P.val,(Matrix.mem_specialUnitaryGroup_iff.mp P.property).1⟩) ht rfl hx hy

theorem off_flat (ht : 0 < t) (hx : Tangent X) (ho : off P X) :
    H t P X X = 0 := by
  have he (r : ℝ) : space (by decide) t P (r • X) = density t P := by
    rw [space_ray _ ht P hx]
    set s := r / 2
    let V : unitary (Mat 3) := ⟨(ray X hx.path s).val,
      (Matrix.mem_specialUnitaryGroup_iff.mp (ray X hx.path s).property).1⟩
    apply density_conjugate (by decide) ht _ _ (star V)
    change P.val * NormedSpace.exp (r • X) * _ = _
    have hv : (star V).val = NormedSpace.exp ((-s) • X) :=
      congrArg Subtype.val (ray_reverse hx s).symm
    have hc : SemiconjBy P.val (s • X) ((-s) • X) := by
      change P.val * _ = _ * P.val
      unfold off at ho
      rw [neg_smul,neg_mul,smul_mul_assoc,ho,mul_neg,smul_neg,neg_neg,mul_smul_comm]
    rw [hv,mul_assoc,← NormedSpace.exp_add_of_commute
      (((Commute.refl X).smul_left r).smul_right (-s)),← add_smul,
      show r + -s = s by unfold s; ring,hc.exp_right.eq]
  rw [H,← second_line (space_smooth _ ht _)]
  simp_rw [he]
  simp [iteratedDeriv_succ,iteratedDeriv_zero]

theorem off_off (ht : 0 < t) (hx : Tangent X) (ho : off P X)
    (hy : Tangent Y) (hp : off P Y) : H t P X Y = 0 := by
  have hz : off P (X+Y) := by rw [off,add_mul,ho,hp,neg_add,mul_add]
  have hh := off_flat ht ((MetricHeat.directions 3).add_mem hx hy) hz
  simp only [map_add,_root_.add_apply,H_sym ht P Y X,off_flat ht hx ho,off_flat ht hy hp] at hh
  linarith
end
end HeatKernel.FirstFoot.Triangle
