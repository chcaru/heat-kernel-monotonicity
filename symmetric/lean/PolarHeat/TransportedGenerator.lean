/-
Transport the stabilizer generator to each frame direction.
-/
import PolarHeat.WheelCalculus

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

variable {ι : Type} [DecidableEq ι]

def wing (f : ι → T) (o : ι) (A : H →L[ℝ] H) (i : ι) :=
  if i = o then A else ⁅M.wheel f o i,A⁆

lemma wing_origin (f : ι → T) (o : ι) (A : H →L[ℝ] H) : M.wing f o A o = A := if_pos rfl

lemma wing_move (f : ι → T) (A : H →L[ℝ] H) {o i : ι} (h : i ≠ o) :
    M.wing f o A i = ⁅M.wheel f o i,A⁆ := if_neg h

end SymmetricPair
end
end PolarHeat
