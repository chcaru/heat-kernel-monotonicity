/-
Residual identity for the exactly normalized Gaussian and the second transport polynomial.
-/
import PolarHeat.DefectAllWalls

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

variable [MeasurableSpace V] [BorelSpace V]

theorem gaussian_defect (s : ℝ) (hu : 0 < u) (x : V) :
    let f := fun r z => gaussian R q d r s z * a.B d r s z
    HasDerivAt (fun r => f r x)
      (L₀ R q (f u) x + a.potential x * f u x -
        u^2 * gaussian R q d u s x * a.rest d (s,x)) u := by
  have hd := (a.defect_all c w e s hu x).div_const (wholeMass R q)
  let f := fun r z => gaussian R q d r s z * a.B d r s z
  have he (r : ℝ) : f r = fun z => a.kernel d r s z / wholeMass R q := by
    ext z
    unfold f gaussian kernel
    rw [div_mul_eq_mul_div]
  dsimp only
  change HasDerivAt (fun r => f r x) (L₀ R q (f u) x + a.potential x * f u x -
      u^2 * gaussian R q d u s x * a.rest d (s,x)) u
  simp_rw [he]
  rw [(a.kernel_sym c w e u s).divisor c]
  convert! hd using 1
  unfold gaussian
  ring

end Gauge

end
end PolarHeat.Stratum
