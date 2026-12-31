/-
The first nonzero logarithmic slope in every angular scale.
-/
import PolarHeat.GrassmannAngularHeat
import PolarHeat.GrassmannCancellationExample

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

theorem angular_slope [CompactSpace W] {r : ℝ} {P : Ordered 2 → W}
    (a : Framed r P) (j : Canonical H) :
    let G := fun t (x : plane 2) => H t (P (angles 0)) (P (angles x))
    let x := ClassicalType.point (axis 2) 1 2
    let d := direction (axis 2) 1 2
    Tendsto (fun t => (fderiv ℝ (G t) x d / G t x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (r * (405/4 - 27*√3/4*π - 6*π^2) / π^2)) := by
  intro U x d
  obtain ⟨G,h,-,-,-,-,-,l⟩ := cancellation_example
  have y := (h.angular a j).1
  have hp : 0 < 8*r := mul_pos (by norm_num) a.positive
  have e : Tendsto (fun t : ℝ => 8*r*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun _ ht =>
      mul_pos hp ht⟩
    simpa using! ((continuous_const.mul continuous_id :
      Continuous (fun t : ℝ => 8*r*t)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  convert ((l.comp e).const_mul (8*r)).congr' _ using 2
  · unfold size
    ring
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [show U t = G (8*r*t) from funext (y t ht),Function.comp_apply]
  rw [← mul_div_assoc,mul_div_mul_left _ _ hp.ne']

end Flat

end
end PolarHeat.ThreePlane
