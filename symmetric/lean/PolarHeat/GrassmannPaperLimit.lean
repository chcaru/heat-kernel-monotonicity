/-
The exact coefficient of the paper for the logarithm of the kernel on the angular line with unit coordinate scale.
-/
import PolarHeat.GrassmannLineDerivative

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

open RotationGroup NormedSpace

attribute [local instance] RotationGroup.euclidean
variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

open Real ClassicalType PDE
namespace Flat

open Riemann MeasureTheory
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {Y Z : Type} [MetricSpace Y] [ChartedSpace (odd s) Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,odd s) y)]

variable {W : Type} [MetricSpace W] {P : Ordered s → W}
    {G : ℝ → plane s → ℝ} {H : ℝ → W → W → ℝ}

theorem normalized_slope [CompactSpace W] {P : Ordered 2 → W}
    (a : Framed (π^2) P) (j : Canonical H) :
    let x := ClassicalType.point (axis 2) 1 2
    let d := direction (axis 2) 1 2
    let C := 405/4 - 27*√3/4*π - 6*π^2
    0 < C ∧ Tendsto (fun t => deriv (fun u : ℝ =>
      log (H t (P (angles 0)) (P (angles (x+u • d))))) 0 / t)
        (𝓝[>] (0:ℝ)) (𝓝 C) := by
  intro x d C
  constructor
  · obtain ⟨_,_,-,-,-,-,⟨_,_,-,-,e,h⟩,-⟩ := cancellation_example
    rw [e] at h
    exact (div_pos_iff_of_pos_right (by unfold size; positivity : 0 < size)).mp h
  have ht := angular_slope a j
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 Real.pi_ne_zero)] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with t hp
  rw [log_angular_line a j x d hp (by decide)]

end Flat

end
end PolarHeat.ThreePlane
