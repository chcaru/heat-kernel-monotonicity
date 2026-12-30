/-
A four-dimensional counterexample to the converse of the maximal-flat implication.
-/
import PolarHeat.RoundExistence
import PolarHeat.FailedConverse

open Real Module

namespace PolarHeat.Round
noncomputable section

/-- Two round two-spheres, with radii one and square root of three, modulo simultaneous
antipodes. The metric, smooth realization, intrinsic flat kernels and ambient kernel exist. -/
theorem counterexample :
    ∃ (X : Type) (_ : MetricSpace X) (p : Pair (EuclideanSpace ℝ (Fin 3)) → X),
      Projection 1 (√3) p ∧ FailedConverse X := by
  obtain ⟨X,m,p,h⟩ := JointMetric.projection (EuclideanSpace ℝ (Fin 3)) zero_lt_one
    (by positivity : 0 < √3)
  exact ⟨X,m,p,h,h.converse (by simp)⟩

end
end PolarHeat.Round
