/-
Lift the canonical torus heat kernel to Euclidean space with the exact normalization.
-/
import PolarHeat.TorusCovolume
import PolarHeat.FlatWalkKernel
import PolarHeat.FlatFailure

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable [MeasurableSpace V] [BorelSpace V]
    {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

def gaussianScale (L : Submodule ℤ V) (t : ℝ) :=
  ZLattice.covolume L volume / (4*π*t)^((finrank ℝ V:ℝ)/2)

theorem gaussianScale_pos (ht : 0 < t) : 0 < gaussianScale L t := by
  exact div_pos (ZLattice.covolume_pos L volume) (by positivity)

include k in
theorem Canonical.periodized (ht : 0 < t) (x y : V) :
    K t (proj L x) (proj L (x+y)) = gaussianScale L t * theta L (4*t)⁻¹ y := by
  obtain ⟨n,b,rfl⟩ := basis_of_periods L
  letI := borel (Flat (periods b))
  haveI : BorelSpace (Flat (periods b)) := ⟨rfl⟩
  haveI := FlatLaw.compact (periods b)
  rw [Walk.Heat.unique k (FlatLaw.intrinsic b) ht,FlatLaw.heat,FlatLaw.scale_covolume,flatHeat,
    descended_eq (flat_periodic _ t) (x := y) (by simp)]
  rfl

include k in
theorem Canonical.fderiv (ht : 0 < t) (q : V) :
    HasFDerivAt (fun y => K t 0 (proj L y)) (gaussianScale L t • dtheta L (4*t)⁻¹ q) q := by
  have he (y) := k.periodized ht 0 y
  simp only [map_zero,zero_add] at he
  simp_rw [he]
  exact (theta_deriv _ (by positivity) q).const_mul _
end
end PolarHeat
