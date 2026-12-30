/-
Fixed directional derivatives of the actual heat kernel, in both expansions.
-/
import PolarHeat.TorusGradient

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable [MeasurableSpace V] [BorelSpace V]
    {n : ℕ} {b : Basis (Fin n) ℝ V}
    {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

def FlatLaw.slope (K : ℝ → Flat L → Flat L → ℝ) (q v : V) (t : ℝ) :=
  fderiv ℝ (fun y => K t 0 (proj L y)) q v

open FlatLaw

include k
theorem Canonical.slope (ht : 0 < t) (q v : V) :
    FlatLaw.slope K q v t = gaussianScale L t * dtheta L (4*t)⁻¹ q v := by
  rw [FlatLaw.slope,(k.fderiv ht q).fderiv,smul_apply,smul_eq_mul]

theorem Canonical.distance (ht : 0 < t) (q v : V) :
    FlatLaw.slope K q v t = -(gaussianScale L t / (2*t)) *
      (distanceSeries L q v).value (4*t)⁻¹ := by
  rw [k.slope ht,dtheta_series _ (by positivity)]
  ring

omit k in
theorem Canonical.frequency {F : ℝ → Flat (periods b) → Flat (periods b) → ℝ}
    (hk : Canonical F) (ht : 0 < t) (q v : V) :
    FlatLaw.slope F q v t = (spectralSeries b q v).value t := by
  rw [hk.slope ht,dpoisson b ht,← mul_assoc,← show FlatLaw.scale b t = gaussianScale (periods b) t
    from scale_covolume b _,scale,inv_mul_cancel₀ (poissFactor_pos _ (by positivity)).ne',one_mul]
end
end PolarHeat
