/-
The normalized gradient for the flat quotient in §7.
-/
import PolarHeat.TorusMoment
import PolarHeat.TorusPullback

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable [MeasurableSpace V] [BorelSpace V]
    {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

include k
theorem Canonical.gradient (ht : 0 < t) (q : V) :
    HasGradientAt (fun y => K t 0 (proj L y))
      ((-ZLattice.covolume L volume / (2*t*(4*π*t)^((finrank ℝ V:ℝ)/2))) •
        ∑' z : L, exp (-‖q-(z:V)‖^2/(4*t)) • (q-(z:V))) q := by
  have h := (k.fderiv ht q).hasGradientAt
  rw [map_smul,theta_gradient (by positivity),smul_smul,gaussianScale] at h
  convert h using 1
  congr 1
  · ring
  refine tsum_congr fun z => ?_
  rw [bell,show -‖q-(z:V)‖^2/(4*t) = -(4*t)⁻¹ * ‖q-(z:V)‖^2 by ring]
end
end PolarHeat
