/-
Both pair symmetries of the normal metric jet and the directional derivative needed in the Koszul formula.
-/
import PolarHeat.MetricLineDerivatives

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H}

open Geometry

variable {g : T → Form T} (r : Radial M g)

include r

theorem swap (u w v z : T) : metricHess g u w v z = metricHess g u w z v := by
  unfold metricHess
  rw [show (fun x => g x v z) = fun x => g x z v from funext fun x => r.symm x v z]

theorem exchange (u w v z : T) : metricHess g u w v z = metricHess g w u v z :=
  (((component r.smooth v z).of_le (m:=2) (by decide)).contDiffAt (x:=0)).isSymmSndFDerivAt (by simp) u w

theorem derivative (u w v z : T) :
    HasDerivAt (fun t : ℝ => fderiv ℝ g (t • u) w v z) (metricHess g u w v z) 0 := by
  have he : (fun t : ℝ => fderiv ℝ g (t • u) w v z) =
      fun t : ℝ => fderiv ℝ (fun x => g x v z) (t • u) w :=
    funext fun _ => (tensor_deriv (r.smooth.differentiable (by simp) _) _ _ _).symm
  rw [he]
  have hd := linear ((component r.smooth v z).fderiv_right (m:=∞) (by simp)) u 0
  simpa only [zero_smul,map_zero,add_zero,metricHess] using! hd.clm_apply (hasDerivAt_const 0 w)

end NormalCurvature
end
end PolarHeat
