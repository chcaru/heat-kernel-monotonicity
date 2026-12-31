/-
A skew matrix algebra with two auxiliary linear constraints and trivial joint centralizer.
-/
import PolarHeat.RotationSkewAction

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

structure Constrained (S : Submodule ℝ (Mat ι)) (C D : Mat ι) : Prop where
  skewed : S ≤ skew ι
  closed : ∀ {A B}, A ∈ S → B ∈ S → ⁅A,B⁆ ∈ S
  constraints : ∀ {A}, A ∈ S → Commute C A ∧ Commute D A
  central : ∀ {Z : Mat ι}, Zᵀ = -Z → Commute C Z → Commute D Z →
    (∀ A ∈ S, Commute Z A) → Z = 0

lemma orthogonal_commute (h : Constrained S C D) (hz : A ∈ Sᗮ)
    (hn : ∀ Z ∈ S, ⁅A,Z⁆ ∈ S) : ∀ Z ∈ S, Commute A Z := by
  intro Z hZ
  have e : ⟪⁅A,Z⁆,⁅A,Z⁆⟫ = 0 := by
    have u : ⟪⁅Z,A⁆,⁅A,Z⁆⟫ = -⟪A,⁅Z,⁅A,Z⁆⁆⟫ :=
      action_skew ⟨Z,h.skewed hZ⟩ A _
    have t := (S.mem_orthogonal A).mp hz _ (h.closed hZ (hn Z hZ))
    rw [Bracket.flip Z A,inner_neg_left,neg_inj,real_inner_comm ⁅Z,⁅A,Z⁆⁆ A,t] at u
    exact u
  have t := inner_self_eq_zero.mp e
  rw [Ring.lie_def,sub_eq_zero] at t
  exact t

end
end PolarHeat.RotationGroup
