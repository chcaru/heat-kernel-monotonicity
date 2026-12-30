/-
The joint eigenvalues are symmetric positive semidefinite bilinear forms of rank one.
-/
import PolarHeat.JointCurvature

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

variable (i : M.Root F)

theorem witness : ∃ z ∈ M.joint i.1, z ≠ 0 :=
  exists_mem_ne_zero_of_ne_bot i.2.2

theorem eigen_add (v w u : F) :
    i.1 (v,w+u) = i.1 (v,w) + i.1 (v,u) := by
  obtain ⟨z,hz,hn⟩ := M.witness i
  have hj := M.mem_joint.mp hz
  apply smul_left_injective ℝ hn
  dsimp only
  rw [← hj,add_smul,← hj,← hj,coe_add,M.jac_add_right]

theorem eigen_smul (v w : F) (t : ℝ) : i.1 (v,t • w) = t * i.1 (v,w) := by
  obtain ⟨z,hz,hn⟩ := M.witness i
  have hj := M.mem_joint.mp hz
  apply smul_left_injective ℝ hn
  dsimp only
  rw [← hj,mul_smul,← hj,coe_smul_of_tower,M.jac_smul_right]

include h

theorem eigen_symm (v w : F) : i.1 (v,w) = i.1 (w,v) := by
  obtain ⟨z,hz,hn⟩ := M.witness i
  have hj := M.mem_joint.mp hz
  apply smul_left_injective ℝ hn
  dsimp only
  rw [← hj,← hj,M.jac_flip (h.abelian _ v.2 _ w.2)]

theorem rank_one (v w y u : F) :
    i.1 (v,w) * i.1 (y,u) = i.1 (v,y) * i.1 (w,u) := by
  obtain ⟨z,hz,hn⟩ := M.witness i
  have hj := M.mem_joint.mp hz
  apply smul_left_injective ℝ hn
  have he := DFunLike.congr_fun (M.jac_exchange (h.abelian _ w.2 _ y.2) v u) z
  rw [Module.End.mul_apply,Module.End.mul_apply,hj y u,hj w u,map_smul,map_smul,
    hj v w,hj v y,smul_smul,smul_smul,mul_comm (i.1 (y,u)),mul_comm (i.1 (w,u))] at he
  exact he

theorem positive_direction : ∃ v : F, 0 < i.1 (v,v) := by
  obtain ⟨z,hz,hn⟩ := M.witness i
  have ht (u : F) := M.jac_eigen_nonneg hn (M.mem_joint.mp hz u u)
  by_contra! he
  apply i.2.1
  funext ⟨v,w⟩
  have hm := M.rank_one h i v w v w
  rw [le_antisymm (he v) (ht v),zero_mul] at hm
  exact (mul_eq_zero.mp hm).elim id id

end SymmetricPair
end
end PolarHeat
