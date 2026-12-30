/-
Realization of the matrix orbit with intrinsic distances, symmetries and radial translations.
-/
import PolarHeat.FlatPeriods
import PolarHeat.Symmetry

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

/-- A metric realization of the matrix model, with a specified embedding and pole. -/
structure Orbit (M : SymmetricPair T H) (X : Type) [MetricSpace X] where
  b : X → H
  continuous : Continuous b
  inj : Function.Injective b
  o : X
  center : b o = M.o
  move : (H →L[ℝ] H) → X ≃ᵢ X
  action : ∀ {U}, U ∈ M.G → ∀ x, b (move U x) = U (b x)
  exp : T → X
  image : ∀ v, b (exp v) = M.point v
  shortest : ∀ y, ∃ v, exp v = y ∧ ‖v‖ = dist o y
  joined : Joined X
  sym : Symmetries X
  short : ∃ r > 0, r ≤ sym.r ∧ ∀ v, ‖v‖ < r → dist o (exp v) = ‖v‖

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

theorem zero : q.exp 0 = q.o := q.inj ((q.image 0).trans (M.point_zero.trans q.center.symm))

theorem move_one (x : X) : q.move 1 x = x := q.inj (q.action M.one x)

theorem mul (hu : U ∈ M.G) (hv : V ∈ M.G) (x : X) :
    q.move (U*V) x = q.move U (q.move V x) := by
  apply q.inj
  rw [q.action (M.mul hu hv),q.action hu,q.action hv]
  rfl

theorem inverse (hu : U ∈ M.G) (x : X) : q.move (star U) (q.move U x) = x := by
  rw [← q.mul (M.inv hu) hu,(M.unitary hu).2,q.move_one]

theorem transitive (y : X) : ∃ U ∈ M.G, q.move U q.o = y := by
  obtain ⟨v,rfl,-⟩ := q.shortest y
  exact ⟨_,M.travel_mem v,q.inj (by rw [q.action (M.travel_mem v),q.center,q.image];rfl)⟩

theorem natural (hu : U ∈ M.K) (v : T) :
    q.exp (M.action U v) = q.move U (q.exp v) := by
  apply q.inj
  rw [q.image,M.point_action hu,q.action hu.1,q.image]

theorem translated {v w : T} (hc : Commute (M.P v) (M.P w)) :
    q.exp (v+w) = q.move (M.travel v) (q.exp w) := by
  apply q.inj
  rw [q.image,M.point_add hc,q.action (M.travel_mem v),q.image]

end Orbit
end SymmetricPair
end
end PolarHeat
