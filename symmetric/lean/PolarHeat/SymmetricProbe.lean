/-
Probe weak solutions by a symmetric function of distance. The dimension parameter is half the real dimension.
-/
import PolarHeat.MetricGaussian
import PolarHeat.LocalTrial

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

def probe (d t : ℝ) (x : X) : C(X,ℝ) :=
  ⟨fun y => t^(-d) * Walk.bump t x y,continuous_const.mul (Walk.bump_row _ _)⟩

theorem probe_eq (d t : ℝ) (x y : X) :
    probe d t x y = t^(-d) * exp (-(dist y x)^2/(4*t)) := by
  rw [dist_comm]
  rfl

theorem probe_comm (d t : ℝ) (x y : X) : probe d t x y = probe d t y x := by
  rw [probe_eq,probe_eq,dist_comm]

theorem probe_pos (ht : 0 < t) (d : ℝ) (x y : X) : 0 < probe d t x y := by
  rw [probe_eq]
  positivity

lemma probe_continuous (d t : ℝ) : Continuous (probe (X:=X) d t) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_const.mul (Walk.continuous_bump t)

end
end PolarHeat.Riemann.Diffusion
