/-
Align two real vectors of equal length by a Householder reflection.
-/
import SpinCover.SpinRotors

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

variable {u v x : Plane n}

def normalize (x : Plane n) := ((‖x‖:ℂ)⁻¹) • x

theorem unit (hx : realForm n x = x) (hn : x ≠ 0) : UnitVector (normalize x) := by
  refine ⟨?_,?_⟩
  · rw [normalize,(realForm n).smul,hx,map_inv₀,Complex.conj_ofReal]
  rw [normalize,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem fixed_sub (hu : realForm n u = u) (hv : realForm n v = v) :
    realForm n (u-v) = u-v := by
  apply add_right_cancel (b := realForm n v)
  rw [← (realForm n).add,sub_add_cancel,hu,hv,sub_add_cancel]

theorem alignment (hu : UnitVector u) (hv : UnitVector v) (h : u ≠ v) :
    mirror (normalize (u-v)) u = -v := by
  have hn := (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  have hi : ⟪u,v⟫_ℂ = ⟪v,u⟫_ℂ := by
    have he := (realForm n).form u v
    rw [hu.fixed,hv.fixed,inner_conj_symm] at he
    exact he
  have he : 2*⟪u-v,u⟫_ℂ = (↑‖u-v‖ : ℂ)^2 := by
    rw [← RCLike.ofReal_eq_complex_ofReal,← inner_self_eq_norm_sq_to_K]
    simp only [inner_sub_left,inner_sub_right,hi]
    simp only [inner_self_eq_norm_sq_to_K,hu.length,hv.length]
    ring
  rw [(unit (fixed_sub hu.fixed hv.fixed) (sub_ne_zero.mpr h)).apply,normalize,inner_smul_left,
    map_inv₀,Complex.conj_ofReal,smul_smul]
  have hc : (2*((↑‖u-v‖ : ℂ)⁻¹*⟪u-v,u⟫_ℂ))*(↑‖u-v‖ : ℂ)⁻¹ = 1 := by
    rw [mul_left_comm,he]
    field_simp
    exact div_self (Complex.ofReal_ne_zero.mpr hn)
  rw [hc,one_smul]
  abel

theorem orth (hu : UnitVector u) (h : ⟪u,v⟫_ℂ = 0) :
    mirror u v = -v := by simp [hu.apply,h]

theorem orth_normalized (hu : realForm n u = u) (hn : u ≠ 0) (h : ⟪u,v⟫_ℂ = 0) :
    mirror (normalize u) v = -v :=
  orth (unit hu hn) (by rw [normalize,inner_smul_left,h,mul_zero])
end
end HeatKernel.Spin
