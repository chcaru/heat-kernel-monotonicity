/-
The doubled root multiplicities produce the six directions, the generator and its square identities.
-/
import PolarHeat.ReindexRotation
import PolarHeat.SixSeed
import PolarHeat.CommutingSides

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

namespace DoubleAxes
variable {M} (d : M.DoubleAxes X r)
include d

variable [FiniteDimensional ℝ T]

theorem six_rotation : ∃ v : Fin 6 → T, ∃ o b A, M.RotationSeed v o b A := by
  obtain ⟨f,hf⟩ := d.short_six
  exact ⟨_,_,_,_,hf.start.reindex (finProdFinEquiv (m := 3) (n := 2))⟩

end DoubleAxes

end SymmetricPair
end
end PolarHeat
