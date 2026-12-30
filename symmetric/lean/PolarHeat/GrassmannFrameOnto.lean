/-
Exponential vectors reach every oriented three-plane, with exactly the usual oriented identifications.
-/
import PolarHeat.OrientedGrassmannModel
import PolarHeat.OrientedOrbitImage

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

open CartanMatrix
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

variable {D : CartanMatrix.System T G} {o : D.Orientation}

variable {M} [FiniteDimensional ℝ T] {X : Type} [MetricSpace X] [CompactSpace X]
    (q : M.Orbit X)

open ThreePlane
variable {s : ℕ} {e : T ≃ₗ[ℝ] Tangent s} (d : M.MatchedPeriods F (orientation e))
include d q

theorem MatchedPeriods.frames (A : ThreePlane.Frame s) (ha : Stiefel A) :
    ∃ x, Same (ThreePlane.point (e x)) A := by
  obtain ⟨U,hu,rfl⟩ := frame_word e ha
  obtain ⟨x,hx⟩ := d.onto q hu
  exact ⟨_,(same_frame e ((ThreePlane.system e).shift_mem x) hu.mem).mp hx⟩

theorem MatchedPeriods.frame_eq (x y : T) :
    q.exp x = q.exp y ↔ Same (ThreePlane.point (e x)) (ThreePlane.point (e y)) :=
  (d.exponential q x y).trans (same_frame e ((ThreePlane.system e).shift_mem x)
    ((ThreePlane.system e).shift_mem y))

end SymmetricPair
end
end PolarHeat
