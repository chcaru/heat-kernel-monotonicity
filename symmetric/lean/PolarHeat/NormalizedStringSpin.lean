/-
Normalize the Clifford velocity so that the mixed rotation is an isometry between short spaces.
-/
import PolarHeat.ShortLineComparison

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

theorem spin_square (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b)
    (hn : ‖u‖^2 * ⟪b,a⟫ = 2) :
    M.spin a u (M.spin a u v) = -v := by
  have he := r.clifford h hu hu hv
  rw [real_inner_self_eq_norm_sq,hn,neg_smul,← smul_neg,← two_smul ℝ] at he
  exact smul_right_injective _ two_ne_zero he

theorem norm_spin (hu : u ∈ M.rootSpace a) (hv : v ∈ M.rootSpace b)
    (hn : ‖u‖^2 * ⟪b,a⟫ = 2) :
    ‖M.spin a u v‖ = ‖v‖ := by
  have he := M.spin_skew a u v (M.spin a u v)
  rw [r.spin_square h hu hv hn,inner_neg_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

end StringStep
end SymmetricPair
end
end PolarHeat
