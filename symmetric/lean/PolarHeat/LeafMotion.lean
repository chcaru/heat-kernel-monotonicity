/-
The translations act by isometries on the exponential image and move the pole to every point.
-/
import PolarHeat.FactorLogarithms

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable {D : Submodule ℝ T} {v w : T}

def param (D : Submodule ℝ T) (a : D) : q.piece D := q.coord a.2

theorem param_zero : q.param D 0 = q.base D := Subtype.ext q.zero

theorem param_cont [CompactSpace X] (D : Submodule ℝ T) : Continuous (q.param D) :=
  (q.exp_cont.comp continuous_subtype_val).subtype_mk _

open Submodule

namespace Leaf
variable {q} [FiniteDimensional ℝ T] (l : q.Leaf D)

def shift (a : D) (x : q.piece D) : q.piece D :=
  ⟨q.move (M.travel a) x,by
    obtain ⟨v,hv,he⟩ := x.property
    rw [← he]
    exact l.sum.closed_shift q a.2 hv⟩

theorem shift_undo (a : D) (x : q.piece D) : l.shift (-a) (l.shift a x) = x := by
  apply Subtype.ext
  change q.move (M.travel (-(a:T))) (q.move (M.travel a) x) = _
  rw [M.travel_neg,q.inverse (M.travel_mem _)]

def transport (a : D) : q.piece D ≃ᵢ q.piece D where
  toFun := l.shift a
  invFun := l.shift (-a)
  left_inv := l.shift_undo a
  right_inv x := by simpa using l.shift_undo (-a) x
  isometry_toFun := Isometry.of_dist_eq (fun x y => (q.move (M.travel a)).dist_eq x y)

theorem pole (a : D) : l.transport a (q.base D) = q.param D a :=
  Subtype.ext (q.shift_pole a)

def represent (x : q.piece D) : D := ⟨q.lift x,q.lift_mem x⟩

theorem centered (x : q.piece D) : l.transport (represent x) (q.base D) = x :=
  (l.pole _).trans (Subtype.ext (q.lift_eq x))

theorem back (a : D) (x : q.piece D) : (l.transport a).symm x = l.transport (-a) x := rfl

theorem embed (a : D) (x : q.piece D) :
    q.b (l.transport a x) = M.travel a (q.b x) := q.action (M.travel_mem a) x

theorem model (a v : D) :
    q.b (l.transport a (q.param D v)) = M.travel a (M.point v) := by
  rw [l.embed]
  exact congrArg _ (q.image v)

end Leaf
end Orbit
end SymmetricPair
end
end PolarHeat
