/-
The tangent block of an isolated root has dimension one plus its multiplicity, with the root space as the transverse plane.
-/
import PolarHeat.TangentBlock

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

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

open Deck Real
variable {j : M.Root F}

variable (hi : isolated (M.roots h) i)
include hi

include h in
omit hi [FiniteDimensional ℝ T] in
theorem flat_joint (hy : w ∈ M.joint i.val) (x : F) : ⟪(x:T),w⟫ = 0 :=
  ((M.orthogonal h).isOrtho (Ne.symm i.2.1)).inner_eq
    (by rw [M.joint_zero h]; exact x.2) hy

theorem solo_dimension : finrank ℝ (M.tangentBlock h i) = 1 + finrank ℝ (M.joint i.val) := by
  let a := M.weight h i
  have ha : (a:T) ≠ 0 := fun he => M.weight_ne h i (Subtype.ext he)
  have hd : Disjoint (ℝ ∙ (a:T)) (M.joint i.val) := by
    rw [Submodule.disjoint_def]
    intro z hz hm
    obtain ⟨t,ht⟩ := mem_span_singleton.mp hz
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      _ = ⟪t • (a:T),z⟫ := by rw [ht]
      _ = 0 := by rw [real_inner_smul_left,M.flat_joint h hm a,mul_zero]
  have hh := finrank_sup_add_finrank_inf_eq (ℝ ∙ (a:T)) (M.joint i.val)
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton ha] at hh
  rw [M.solo_side h hi]
  exact hh

theorem solo_two : 2 ≤ finrank ℝ (M.tangentBlock h i) := by
  have hn : 0 < (finrank ℝ (M.joint i.val) : ℝ) := M.positive_rank h i
  have hg : 0 < finrank ℝ (M.joint i.val) := by exact_mod_cast hn
  rw [M.solo_dimension h hi]
  omega

theorem solo_perp (hw : w ∈ M.tangentBlock h i) (ho : ⟪(M.weight h i:T),w⟫ = 0) :
    w ∈ M.joint i.val := by
  rw [M.solo_side h hi] at hw
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨t,rfl⟩ := mem_span_singleton.mp hx
  rw [inner_add_right,M.flat_joint h hy,add_zero,real_inner_smul_right] at ho
  have hn : (M.weight h i:T) ≠ 0 := fun he => M.weight_ne h i (Subtype.ext he)
  rw [(mul_eq_zero.mp ho).resolve_right (inner_self_ne_zero.mpr hn),zero_smul,zero_add]
  exact hy

end SymmetricPair
end
end PolarHeat
