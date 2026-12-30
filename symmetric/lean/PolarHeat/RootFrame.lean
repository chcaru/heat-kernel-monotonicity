/-
Normalize the restricted roots by pi, count their multiplicities and provide the Jacobi frame from their joint eigenspaces.
-/
import PolarHeat.RootResolution
import PolarHeat.JacobiFrame
import PolarHeat.RootMass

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

open PDE Real

def roots (h : M.Flat F) (i : M.Root F) : Factor F where
  a := (π:ℝ)⁻¹ • M.weight h i
  m := finrank ℝ (M.joint i.1)
  nonneg := by positivity

theorem normalization : π • (M.roots h i).a = M.weight h i :=
  smul_inv_smul₀ Real.pi_ne_zero _

theorem pairing (v : F) : π * ⟪(M.roots h i).a,v⟫ = ⟪M.weight h i,v⟫ := by
  rw [← real_inner_smul_left,M.normalization]

theorem positive_rank : 0 < (M.roots h i).m := by
  obtain ⟨v,hv,hn⟩ := M.witness i
  have ht : Nontrivial (M.joint i.1) :=
    ⟨⟨⟨v,hv⟩,0,fun he => hn (congrArg Subtype.val he)⟩⟩
  exact Nat.cast_pos.mpr (Module.finrank_pos_iff.mpr ht)

theorem roots_ne : (M.roots h i).a ≠ 0 := by
  intro he
  have hw := M.normalization h i
  rw [he,smul_zero] at hw
  exact M.weight_ne h i hw.symm

theorem simple : PDE.Simple (M.roots h) where
  positive := M.positive_rank h
  distinct i j h' := by
    apply M.weight_simple h
    rw [← M.normalization h i,← M.normalization h j]
    rcases h' with he | he
    · exact Or.inl (by rw [he])
    · exact Or.inr (by rw [he,smul_neg])

variable [Fintype (M.Root F)]

def frame (h : M.Flat F) : JacobiFrame (M.roots h) where
  E := T
  axis := F.subtypeₗᵢ
  root i := M.joint i.1
  rank _ := rfl
  resolve x := by
    change ‖x‖^2 = ‖F.subtype.range.starProjection x‖^2 + _
    have he := congrArg (fun W : Submodule ℝ T => W.starProjection x) (range_subtype F)
    rw [he]
    exact M.parseval h x

end SymmetricPair
end
end PolarHeat
