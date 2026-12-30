/-
The time defect is continuous and has the same formula on all strata.
-/
import PolarHeat.IncidentKernelRegular

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

namespace Gauge
variable (a : Gauge R q) (c : CentralForm R L) (w : Weyl R) (e : Line R q d)
include c w e

theorem defect_all (s : ℝ) (hu : 0 < u) (x : V) :
    HasDerivAt (fun v => a.kernel d v s x)
      (L₀ R q (a.kernel d u s) x + a.potential x * a.kernel d u s x -
        u^2 * Y R q d u s x * a.rest d (s,x)) u := by
  have hk := a.kernel_sym c w e u s
  have hv : Continuous a.potential := (slice_smooth (a.stable c w).smooth 0).continuous
  have hr : Continuous (fun y => a.rest d (s,y)) :=
    (slice_smooth (a.transport c w e).2.2.smooth s).continuous
  apply extend_evolution (q := q) c (a.kernel_joint c w e s hu)
    ((hk.extension.continuous.add (hv.mul (a.kernel_reg c w e u s).continuous)).sub
      ((continuous_const.mul (Y_smooth R q d u s).continuous).mul hr))
  refine Eventually.of_forall fun y hy => ?_
  change HasDerivAt _ (L₀ R q (a.kernel d u s) y + a.potential y * a.kernel d u s y -
      u^2 * Y R q d u s y * a.rest d (s,y)) u
  rw [hk.op_free hy]
  exact a.kernel_time c w e hy s hu

end Gauge

end
end PolarHeat.Stratum
