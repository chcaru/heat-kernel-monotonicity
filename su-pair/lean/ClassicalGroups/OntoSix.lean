/-
The final column is forced by orientation. All rotations have lifts.
-/
import ClassicalGroups.MatchColumns

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cover
noncomputable section

open Turns MatrixHeat SmallRanks
open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped Matrix.Norms.L2Operator ComplexConjugate InnerProductSpace
open Matrix

variable {A B : Mat 4}

theorem last_identity (g : Ortho) (hg : Fixed g 5) : g = 1 := by
  let z := ⟪std 5,g.val (std 5)⟫_ℂ
  have hi (i : Fin 6) (h : i ≠ 5) : g.val (std i) = std i :=
    hg i (by omega)
  have hl : g.val (std 5) = z • std 5 := by
    have he (i : Fin 6) (h : i ≠ 5) : ⟪std i,g.val (std 5)⟫_ℂ = 0 := by
      calc
        _ = ⟪g.val (std i),g.val (std 5)⟫_ℂ := by rw [hi i h]
        _ = 0 := by rw [g.val.inner_map_map,std_inner,if_neg h]
    refine (std.sum_repr _).symm.trans ?_
    rw [sum_eq_single 5,OrthonormalBasis.repr_apply_apply]
    · intro i _ h
      rw [OrthonormalBasis.repr_apply_apply,he i h,zero_smul]
    simp
  let f (i : Fin 6) := if i=5 then z else 1
  have hf (i) : g.val (std i) = f i • std i := by
    by_cases h : i=5
    · rw [h,hl,show f 5 = z from if_pos rfl]
    rw [hi i h,show f i = 1 from if_neg h,one_smul]
  have hd := (det_eigen std f hf).symm.trans g.property.2
  have hz : z = 1 := by simpa [f] using hd
  apply Subtype.ext
  apply Polar.motion_eq std
  intro i
  simpa [f,hz] using hf i

theorem onto : Function.Surjective project := by
  intro g
  obtain ⟨U,hU⟩ := initial g 5 le_rfl
  have hh := last_identity _ hU
  exact ⟨U⁻¹,by rw [map_inv,inv_eq_of_mul_eq_one_right hh]⟩
end
end HeatKernel.FirstFoot.Cover
