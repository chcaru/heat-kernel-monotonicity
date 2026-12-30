/-
The probability density is reciprocal covolume, including dimension zero.
-/
import PolarHeat.FlatFactor
import PolarHeat.PeriodAverage
import Mathlib.Algebra.Module.ZLattice.Covolume

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable [MeasurableSpace V] [BorelSpace V] {n : ℕ} (b : Basis (Fin n) ℝ V)

theorem density_covolume :
    (density b : ℝ) * ZLattice.covolume (periods b) volume = 1 := by
  have h := isProbabilityMeasure_iff_real.mp (Harmonic.total_region b)
  rw [Harmonic.regionLaw,measureReal_nnreal_smul_apply,measureReal_restrict_apply_univ] at h
  rwa [ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain b volume)]

theorem FlatLaw.scale_covolume (t : ℝ) :
    scale b t = ZLattice.covolume (periods b) volume / (4*π*t)^((finrank ℝ V:ℝ)/2) := by
  rw [scale,poissFactor,gaussFactor,div_inv_eq_mul,show π*(4*t) = 4*π*t by ring,mul_inv_rev,
    mul_comm,← inv_eq_of_mul_eq_one_right (density_covolume b),div_eq_mul_inv (↑(density b) : ℝ)⁻¹]
end
end PolarHeat
