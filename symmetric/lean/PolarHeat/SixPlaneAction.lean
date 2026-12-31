/-
The two short directions in the same root plane generate the corresponding rotation.
-/
import PolarHeat.CrossAxisAction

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

namespace ShortSix
variable {M} {f : Fin 3 → Fin 2 → T} (d : M.ShortSix X r f)
include d

lemma plane_pair (i : Fin 3) (t p c : Fin 2) :
    M.ad ⁅M.P (f i t),M.P (f i p)⁆ (f i c) =
      (if t = c then f i p else 0) - (if p = c then f i t else 0) := by
  rw [← M.gen_pair (d.toDoubleAxes.nonzero _) (d.toDoubleAxes.nonzero _)
    (d.mem i t) (d.mem i p) (d.toDoubleAxes.twice i),
    M.plane_action (d.toDoubleAxes.nonzero _) (d.mem i t) (d.mem i p)
      (d.toDoubleAxes.twice i) d.flat (d.mem i c),
    d.size,smul_sub,smul_smul,smul_smul,d.dot,d.dot]
  simp [ite_smul]

end ShortSix

end SymmetricPair
end
end PolarHeat
