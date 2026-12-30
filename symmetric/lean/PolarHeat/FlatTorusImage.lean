/-
The metric on a maximal flat is the quotient metric of its full period lattice.
-/
import PolarHeat.MaximalChart
import PolarHeat.MaximalFlats
import PolarHeat.FlatCompact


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

open Metric Set Riemann

variable (q : M.Orbit X) [FiniteDimensional ℝ T] {F G : Submodule ℝ T}
    {S : Set X}

theorem chart_torus (h : M.Flat F) [DiscreteTopology (M.periods h)] :
    Nonempty (range (q.chart F) ≃ᵢ PolarHeat.Flat (M.periods h)) := by
  have hp : Function.Surjective (proj (M.periods h)) := QuotientAddGroup.mk'_surjective _
  refine compare_quotients (rangeFactorization_surjective (f := q.chart F)) hp ?_
  intro u v
  change dist (q.chart F u) (q.chart F v) = _
  rw [q.chart_dist h,(q.flats h).distance (q.chart_base F) (u-v),dist_eq_norm,← map_sub]

theorem all_maximal [CompactSpace X] :
    MaximalFlat S ∧ q.o ∈ S ↔
      ∃ F : Submodule ℝ T, M.Flat F ∧ S = range (q.chart F) := by
  constructor
  · exact fun h => q.maximal_chart h.1 h.2
  rintro ⟨F,h,rfl⟩
  exact ⟨q.chart_maximal h,⟨0,q.zero⟩⟩
end Orbit
end SymmetricPair
end
end PolarHeat
