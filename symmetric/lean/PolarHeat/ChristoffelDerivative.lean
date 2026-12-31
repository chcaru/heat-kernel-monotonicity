/-
Recover the derivative of the Levi-Civita symbols from the scalar metric jet.
-/
import PolarHeat.KoszulLine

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

theorem christoffel (u v w z : T) :
    ⟪fderiv ℝ (fun x => symbols g x v w) 0 u,z⟫ =
      (metricHess g u v w z + metricHess g u w v z - metricHess g u z v w)/2 := by
  have h : ContDiffAt ℝ ∞ (fun x => symbols g x v w) 0 :=
    smooth_symbols (p:=id) (v:=fun _ => v) (w:=fun _ => w) r.smooth.contDiffAt
      (positive r) contDiffAt_id contDiffAt_const contDiffAt_const
  have ht : HasDerivAt (fun t : ℝ => t • u) u 0 := by
    simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const u
  have hd : HasDerivAt (fun t : ℝ => symbols g (t • u) v w)
      (fderiv ℝ (fun x => symbols g x v w) 0 u) 0 := by
    have ha : ContDiffAt ℝ ∞ (fun x => symbols g x v w) ((0:ℝ) • u) := by
      simpa using h
    simpa only [zero_smul,Function.comp_def] using!
      (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 ht
  have he := (((linear r.smooth u 0).clm_apply hd).clm_apply
    (hasDerivAt_const 0 z)).unique (koszul_line r u v w z)
  simpa only [zero_smul,symbols_zero r,map_zero,add_zero,zero_add,r.origin] using! he

end NormalCurvature
end
end PolarHeat
