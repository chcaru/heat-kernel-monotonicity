/-
Commuting isometries on the given orbit. Their common values at the pole cover the whole space.
-/
import PolarHeat.CorrectedFlows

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

open NormedSpace
namespace SideCorrection
variable {M} {D : T →L[ℝ] H →L[ℝ] H} (d : M.SideCorrection D)
include d

variable {X : Type} [MetricSpace X] (q : M.Orbit X)

abbrev left (_d : M.SideCorrection D) (q : M.Orbit X) (v : T) : X ≃ᵢ X :=
  q.move (exp (M.P v + D v))

abbrev right (_d : M.SideCorrection D) (q : M.Orbit X) (v : T) : X ≃ᵢ X :=
  q.move (exp (M.P v - D v))

lemma left_center (v : T) : d.left q v q.o = q.exp v := by
  apply q.inj
  rw [left,q.action (d.left_mem v),q.center,d.left_pole,q.image]

lemma right_center (v : T) : d.right q v q.o = q.exp v := by
  apply q.inj
  rw [right,q.action (d.right_mem v),q.center,d.right_pole,q.image]

lemma interchange (v w : T) (x : X) :
    d.left q v (d.right q w x) = d.right q w (d.left q v x) := by
  rw [left,right,← q.mul (d.left_mem v) (d.right_mem w),(d.flows v w).eq,
    q.mul (d.right_mem w) (d.left_mem v)]

lemma balance (v w : T) : d.left q v (q.exp w) = d.right q w (q.exp v) := by
  rw [← d.right_center q w,d.interchange,d.left_center]

end SideCorrection

end SymmetricPair
end
end PolarHeat
