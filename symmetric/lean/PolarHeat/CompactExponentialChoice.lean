/-
All points in a compact symmetric orbit have exponential representatives in one compact ball.
-/
import PolarHeat.OrientedPole
import PolarHeat.CompactSignDescent
import PolarHeat.SymmetricOrbit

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

include q in
lemma Orbit.compact_choices :
    ∃ B : Set T, IsCompact B ∧ ∀ A ∈ M.G, ∃ v ∈ B, M.point v = A M.o := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall q.o).mp isCompact_univ.isBounded
  refine ⟨Metric.closedBall (0:T) r,isCompact_closedBall ..,?_⟩
  intro A ha
  obtain ⟨v,hv,hn⟩ := q.shortest (q.move A q.o)
  refine ⟨v,?_,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,hn,dist_comm]
    exact hr (Set.mem_univ _)
  rw [← q.image,hv,q.action ha,q.center]

omit [FiniteDimensional ℝ T] in
lemma point_continuous (M : SymmetricPair T H) : Continuous M.point :=
  M.system.shift_continuous.clm_apply continuous_const

end SymmetricPair
end
end PolarHeat
