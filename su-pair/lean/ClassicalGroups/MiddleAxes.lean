/-
The two toral axes at the saddle and nondegenerate scalar Hessians at the central minima.
-/
import ClassicalGroups.RadialZero

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

def H (t : ℝ) (P : SU 3) := second (space (by decide) t P) 0

theorem H_sym (ht : 0 < t) (P : SU 3) (X Y : Mat 3) : H t P X Y = H t P Y X :=
  (space_smooth (by decide) ht P).contDiffAt.isSymmSndFDerivAt (by simp) |>.eq X Y

def A := generator (triple 1 0)
def B := generator (triple 0 1)

theorem tangent_A : Tangent A := ⟨skew _,traceless.mpr (triple_zero _ _)⟩
theorem tangent_B : Tangent B := ⟨skew _,traceless.mpr (triple_zero _ _)⟩

theorem Hx (ht : 0 < t) (x y : ℝ) :
    H t (triple_reduction.group x y) A A = dx (dx heat) t x y := by
  rw [H,← second_line (space_smooth _ ht _)]
  simp_rw [A,on_line ht,mul_one,mul_zero,add_zero]
  rw [iteratedDeriv_comp_const_add 2 (fun u => heat t u y)]
  simp only [add_zero,iteratedDeriv_succ,iteratedDeriv_zero]
  rfl

theorem Hy (ht : 0 < t) (x y : ℝ) :
    H t (triple_reduction.group x y) B B = dy (dy heat) t x y := by
  rw [H,← second_line (space_smooth _ ht _)]
  simp_rw [B,on_line ht,mul_one,mul_zero,add_zero]
  rw [iteratedDeriv_comp_const_add 2 (heat t x)]
  simp only [add_zero,iteratedDeriv_succ,iteratedDeriv_zero]
  rfl

theorem time_other (ht : 0 < t) : 0 < deriv (fun r => density r (center (-1))) t := by
  have h := (vertical ht).2
  rw [← Hy ht,far_point,H,center,scalar_hessian (by decide) _ _ ht tangent_B] at h
  have he : 0 ≤ pairing B B := by rw [MetricHeat.pairing_self tangent_B]; exact speedSq_nonneg _
  exact (div_pos_iff_of_pos_right (by norm_num)).mp (pos_of_mul_pos_left h he)

theorem time_one (ht : 0 < t) : 0 < deriv (fun r => density r (center 1)) t := by
  have h : (fun r => density r (center 1)) =ᶠ[𝓝 t] fun r => density r (center (-1)) :=
    (lt_mem_nhds ht).mono fun r hr =>
      (center_value hr (P := center 1) (.inl rfl)).trans
        (center_value hr (P := center (-1)) (.inr rfl)).symm
  rw [h.deriv_eq]
  exact time_other ht

theorem center_positive (ht : 0 < t) (hp : minimumSet P) (hx : Tangent X) (hne : X ≠ 0) :
    0 < H t P X X := by
  have hc : 0 < pairing X X := by
    rw [MetricHeat.pairing_self hx]
    exact (speedSq_nonneg X).lt_of_ne fun h => hne (MetricHeat.speed_zero h.symm)
  rcases hp with rfl|rfl
  · rw [H,center,scalar_hessian (by decide) _ _ ht hx]
    exact mul_pos (div_pos (time_one ht) (by norm_num)) hc
  rw [H,center,scalar_hessian (by decide) _ _ ht hx]
  exact mul_pos (div_pos (time_other ht) (by norm_num)) hc

theorem H_A (ht : 0 < t) : 0 < H t P0 A A := (Hx ht π 0).symm ▸ middle_x ht
theorem H_B (ht : 0 < t) : H t P0 B B < 0 := (Hy ht π 0).symm ▸ (vertical ht).1
end
end HeatKernel.FirstFoot.Triangle
