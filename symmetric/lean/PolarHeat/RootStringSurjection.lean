/-
Surjectivity at equal multiplicities and the spin inner product identity.
-/
import PolarHeat.RootStringInjection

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
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

namespace StringStep
variable {M} (r : M.StringStep a b) (h : M.Flat F)
include r h

theorem spin_inner (hu : u ∈ M.rootSpace a) (hw : w ∈ M.rootSpace a)
    (hv : v ∈ M.rootSpace b) :
    2 * ⟪M.spin b v u,M.spin b v w⟫ = ⟪b,a⟫ * ‖v‖^2 * ⟪u,w⟫ := by
  rw [← M.spin_swap r.left r.right hu hv r.absent,← M.spin_swap r.left r.right hw hv r.absent]
  have he := congrArg (fun y => ⟪v,y⟫) (r.clifford h hu hw hv)
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  have h₁ := M.spin_skew a u v (M.spin a w v)
  have h₂ := M.spin_skew a w v (M.spin a u v)
  rw [real_inner_comm (M.spin a u v)] at h₂
  linarith

theorem onto [FiniteDimensional ℝ T] (hv : v ∈ M.rootSpace b) (hn : v ≠ 0)
    (he : finrank ℝ (M.rootSpace a) = finrank ℝ (M.rootSpace (a-b)))
    (hy : y ∈ M.rootSpace (a-b)) :
    ∃ u ∈ M.rootSpace a, M.spin b v u = y := by
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp
    (r.injects h hv hn) ⟨y,hy⟩
  exact ⟨_,u.property,(M.spin_swap r.left r.right u.property hv r.absent).symm.trans
    (congrArg Subtype.val hu)⟩

end StringStep
end SymmetricPair
end
end PolarHeat
