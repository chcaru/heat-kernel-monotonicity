/-
Recover the frequency norm and rank from an unsigned joint eigenspace.
-/
import PolarHeat.SignedRootSpace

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

variable [FiniteDimensional ℝ T] (h : M.Flat F)

theorem weight_space (j : M.Root F) : M.rootSpace (M.weight h j) = M.joint j.1 := by
  have he : freq (M.weight h j) = j.1 := by
    funext ⟨v,w⟩
    exact (M.weight_eq h j _ _).symm
  rw [rootSpace,he]

theorem freq_size (ha : a ≠ 0) (hn : M.rootSpace a ≠ ⊥) :
    ∃ j : M.Root F, ‖a‖^2 = ‖M.weight h j‖^2 := by
  have hp : freq a ≠ 0 := by
    intro e
    have g := congrFun e (a,a)
    simp [freq,ha] at g
  let j : M.Root F := ⟨freq a,hp,hn⟩
  let w := M.weight h j
  have e (x : F) : ⟪a,x⟫^2 = ⟪w,x⟫^2 := by
    rw [sq,sq]
    exact M.weight_eq h j x x
  have eq := (e a).trans ((congrArg (fun u : ℝ => u^2) (real_inner_comm a w)).trans (e w))
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at eq
  refine ⟨j,?_⟩
  change ‖a‖^2 = ‖w‖^2
  nlinarith [sq_nonneg ‖a‖,sq_nonneg ‖w‖]
end SymmetricPair
end
end PolarHeat
