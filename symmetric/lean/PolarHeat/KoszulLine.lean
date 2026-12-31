/-
Differentiate the polarized Koszul formula near the origin using openness of invertibility.
-/
import PolarHeat.MetricHessianSymmetry
import PolarHeat.VanishingSymbols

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

variable [FiniteDimensional ℝ T]

open Tensor

include r

theorem koszul_line (u v w z : T) :
    HasDerivAt (fun t : ℝ => g (t • u) (symbols g (t • u) v w) z)
      ((metricHess g u v w z + metricHess g u w v z - metricHess g u z v w)/2) 0 := by
  have ha := (((derivative r u v w z).fun_add
    (derivative r u w v z)).fun_sub (derivative r u z v w)).div_const 2
  refine ha.congr_of_eventuallyEq ?_
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id'.smul continuous_const :
      Continuous (fun t : ℝ => t • u)).tendsto 0
  have he : ∀ᶠ x in 𝓝 0, (g x).IsInvertible :=
    r.smooth.continuous.continuousAt.eventually
      (ContinuousLinearEquiv.isOpen.mem_nhds (positive r).invertible)
  filter_upwards [ht.eventually he] with t h
  rw [symbols,← pairing]
  exact DFunLike.congr_fun (DFunLike.congr_fun h.self_comp_inverse _) _

end NormalCurvature
end
end PolarHeat
