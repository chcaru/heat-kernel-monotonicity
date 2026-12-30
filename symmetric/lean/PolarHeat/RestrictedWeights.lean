/-
Riesz representatives for the restricted roots in the actual tangent metric, unique up to sign.
-/
import PolarHeat.RankOneSpectrum

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] (i : M.Root F)

open InnerProductSpace
include h

theorem represent : ∃ a : F, ∀ v w : F, i.1 (v,w) = ⟪a,v⟫ * ⟪a,w⟫ := by
  obtain ⟨u,hu⟩ := M.positive_direction h i
  let l : F →ₗ[ℝ] ℝ :=
    { toFun := fun v => i.1 (u,v)
      map_add' := fun v w => M.eigen_add i u v w
      map_smul' := fun s v => M.eigen_smul i u v s }
  let a := (toDual ℝ F).symm l.toContinuousLinearMap
  have ha (v : F) : ⟪a,v⟫ = i.1 (u,v) := toDual_symm_apply
  refine ⟨(Real.sqrt (i.1 (u,u)))⁻¹ • a,?_⟩
  intro v w
  rw [real_inner_smul_left,real_inner_smul_left,ha,ha]
  apply mul_right_cancel₀ hu.ne'
  rw [M.rank_one h i v w u u,M.eigen_symm h i v u,M.eigen_symm h i w u]
  have hs := Real.sq_sqrt hu.le
  have hp := Real.sqrt_pos.mpr hu
  field_simp
  rw [hs]

def weight (h : M.Flat F) (i : M.Root F) : F := (M.represent h i).choose

theorem weight_eq (v w : F) :
    i.1 (v,w) = ⟪M.weight h i,v⟫ * ⟪M.weight h i,w⟫ :=
  (M.represent h i).choose_spec v w

theorem weight_ne : M.weight h i ≠ 0 := by
  obtain ⟨v,hv⟩ := M.positive_direction h i
  intro he
  rw [M.weight_eq h,he,inner_zero_left,mul_zero] at hv
  exact lt_irrefl _ hv

theorem weight_simple (j : M.Root F) (hs : M.weight h i = M.weight h j ∨
    M.weight h i = -M.weight h j) : i = j := by
  apply Subtype.ext
  funext ⟨v,w⟩
  rw [M.weight_eq h i,M.weight_eq h j]
  rcases hs with hs | hs <;> simp [hs]

theorem root_eq {z : T} (hz : z ∈ M.joint i.1) (v w : F) :
    M.jac v w z = (⟪M.weight h i,v⟫ * ⟪M.weight h i,w⟫) • z := by
  rw [M.mem_joint.mp hz v w,M.weight_eq h]

end SymmetricPair
end
end PolarHeat
