/-
Rotation taking a real unit vector to another and keeping the common orthogonal complement fixed up to one chosen real axis.
-/
import ClassicalGroups.BladeMirror

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

variable {u v w : Space}

def scaled (u : Space) := (↑(√2 / ‖u‖) : ℂ) • u

theorem scaled_unit (h : T u = u) (hne : u ≠ 0) : UnitRoot (scaled u) where
  fixed := by rw [scaled,T.smul,Complex.conj_ofReal,h]
  norm := by
    have hn := norm_pos_iff.mpr hne
    rw [scaled,inner_smul_left,inner_smul_right,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal,← mul_assoc,← sq,← Complex.ofReal_pow,div_pow,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    push_cast
    field_simp
    exact div_self (Complex.ofReal_ne_zero.mpr hn.ne')

theorem scaled_fix (h : ⟪u,v⟫_ℂ = 0) : mirror (scaled u) v = v := by
  simp [mirror,scaled,h]

theorem exchange (hu : T u = u) (hv : T v = v) (he : ⟪u,u⟫_ℂ = ⟪v,v⟫_ℂ)
    (hne : u ≠ v) : mirror (scaled (u-v)) u = v := by
  have hs := (scaled_unit (fixed_sub hu hv) (sub_ne_zero.mpr hne)).norm
  have hi : ⟪u-v,u-v⟫_ℂ = 2*⟪u-v,u⟫_ℂ := by
    have h : ⟪u,v⟫_ℂ = ⟪v,u⟫_ℂ := (fixed_pair hu hv).symm.trans (inner_conj_symm ..)
    simp only [inner_sub_left,inner_sub_right,he,h]
    ring
  rw [scaled,inner_smul_left,inner_smul_right,hi] at hs
  rw [mirror,scaled,inner_smul_left,smul_smul]
  have hc : conj (↑(√2 / ‖u-v‖) : ℂ)*⟪u-v,u⟫_ℂ*(↑(√2 / ‖u-v‖) : ℂ) = 1 := by
    linear_combination hs / 2
  rw [hc,one_smul,sub_sub_cancel]

abbrev std := EuclideanSpace.basisFun (Fin 6) ℂ

theorem std_fixed (i : Fin 6) : T (std i) = std i := by
  ext j
  by_cases h : j = i <;> simp [std,T,six,SO,realForm,h]

theorem std_inner (i j) : ⟪std i,std j⟫_ℂ = if i=j then 1 else 0 :=
  orthonormal_iff_ite.mp std.orthonormal _ _
end
end HeatKernel.FirstFoot.Cover
