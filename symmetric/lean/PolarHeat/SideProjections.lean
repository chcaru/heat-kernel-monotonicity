/-
Restricted flat and root projections agree with their ambient projections on the tangent side.
-/
import PolarHeat.SideResolution
import PolarHeat.RootFrame
import PolarHeat.RootRestriction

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

open Deck

omit [FiniteDimensional ℝ H] in
theorem nested_projection {A B : Submodule ℝ T} (x : B)
    (hx : A.starProjection x ∈ B) :
    ((A.comap B.subtype).starProjection x : T) = A.starProjection (x:T) := by
  let y : B := ⟨A.starProjection x,hx⟩
  have hy : y ∈ A.comap B.subtype := A.starProjection_apply_mem _
  have he : x-y ∈ (A.comap B.subtype)ᗮ := fun z hz =>
    sub_starProjection_mem_orthogonal (K := A) (x:T) z hz
  have hi := (A.comap B.subtype).starProjection_apply_eq_zero_iff.mpr he
  rw [map_sub,starProjection_eq_self_iff.mpr hy,sub_eq_zero] at hi
  exact congrArg Subtype.val hi

def localAxis (S : Submodule ℝ F) : S →ₗᵢ[ℝ] M.side S where
  toFun v := ⟨v.val,(M.side_axis h).mpr v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem local_range (S : Submodule ℝ F) :
    (M.localAxis h S).toLinearMap.range = F.comap (M.side S).subtype := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact v.val.property
  intro hx
  let v : F := ⟨x,hx⟩
  have hv : v ∈ S := (M.side_axis h).mp x.property
  exact ⟨⟨v,hv⟩,rfl⟩

theorem local_flat (x : M.side S) :
    ‖(M.localAxis h S).toLinearMap.range.starProjection x‖ = ‖F.starProjection (x:T)‖ := by
  rw [congrArg (fun B : Submodule ℝ (M.side S) => B.starProjection x) (M.local_range h S)]
  have he : F.starProjection (x:T) ∈ M.side S :=
    (M.side_axis h).mpr (M.side_project h x.property)
  exact congrArg norm (nested_projection x he)

theorem member_weight (a : Members (M.roots h) S) : M.weight h a.1 ∈ S := by
  rw [← M.normalization]
  exact S.smul_mem _ a.2

theorem local_root (x : M.side S) (a : Members (M.roots h) S) :
    ‖((M.joint a.val.val).comap (M.side S).subtype).starProjection x‖ =
      ‖(M.joint a.val.val).starProjection (x:T)‖ :=
  congrArg norm (nested_projection x (M.side_root h (M.member_weight h a)
    ((M.joint a.val.val).starProjection_apply_mem x)))

end SymmetricPair
end
end PolarHeat
