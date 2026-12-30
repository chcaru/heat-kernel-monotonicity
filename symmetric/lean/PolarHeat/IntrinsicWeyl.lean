/-
The intrinsic restricted roots and their multiplicities are Weyl invariant.
-/
import PolarHeat.RootPermutation
import PolarHeat.RootRotation
import PolarHeat.SignedCorootsSet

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

variable [Fintype (M.Root F)]

theorem weyl : Weyl (M.roots h) := by
  intro i
  obtain ⟨z,hz,hn⟩ := M.unit_root i
  rw [M.mirror_weight h i]
  exact M.invariant h (M.halfTurn_mem h i z) (M.reflects h i hz hn)
    (Submodule.reflection_involutive _)

end SymmetricPair
end
end PolarHeat
