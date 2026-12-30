/-
Nonzero signed root directions are orthogonal to the flat.
-/
import PolarHeat.RealGrassmannNorm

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

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

theorem root_perp (h : M.Flat F) (ha : a ≠ 0) (hu : u ∈ M.rootSpace a) (x : F) :
    ⟪u,(x:T)⟫ = 0 := by
  have he : freq a ≠ freq (0:F) := by
    intro g
    have e := congrFun g (rescaled a,rescaled a)
    simp [freq,dual_pair ha] at e
  have hx : (x:T) ∈ M.rootSpace (0:F) := by rw [M.root_zero h];exact x.property
  exact M.orthogonal h he ⟨_,hu⟩ ⟨_,hx⟩

end SymmetricPair
end
end PolarHeat
