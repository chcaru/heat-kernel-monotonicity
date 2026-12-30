/-
SO(9) is compact in the matrix topology. Its Frobenius norm is three.
-/
import PolarHeat.GrassmannClosed

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

attribute [local instance] frobenius

theorem so_bound {A : G} (ha : A ∈ orthogonalGroup Nine ℝ) : ‖A‖ = 3 := by
  have h := frobenius_square A
  rw [(mem_orthogonalGroup_iff _ _).mp ha,trace_one,Fintype.card_fin] at h
  norm_num at h
  nlinarith [norm_nonneg A]

theorem rotation_compact : IsCompact (↑(specialOrthogonalGroup Nine ℝ) : Set G) := by
  refine (isCompact_closedBall (0 : G) 3).of_isClosed_subset (rotation_closed Nine) ?_
  intro A ha
  rw [Metric.mem_closedBall, dist_zero_right,
    so_bound (mem_specialOrthogonalGroup_iff.mp ha).1]

scoped instance soCompact : CompactSpace SO :=
  isCompact_iff_compactSpace.mp rotation_compact

end
end PolarHeat.Grassmann
