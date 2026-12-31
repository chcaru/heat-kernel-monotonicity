/-
Directional derivatives of variable bilinear forms tested against constant vectors.
-/
import PolarHeat.RadialNormalMetric

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace NormalCurvature

open Geometry

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    {g : T → Form T}

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1500000

theorem linear {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : T → Y} (h : ContDiff ℝ ∞ g) (u : T) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (s • u)) (fderiv ℝ g (t • u) u) t := by
  have he : HasDerivAt (fun s : ℝ => s • u) u t := by
    simpa only [one_smul] using! (hasDerivAt_id' t).smul_const u
  exact (h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t he

def metricHess (g : T → Form T) (u w v z : T) :=
  fderiv ℝ (fderiv ℝ (fun x => g x v z)) 0 u w

theorem component (h : ContDiff ℝ ∞ g) (v w : T) :
    ContDiff ℝ ∞ (fun x => g x v w) :=
  (h.clm_apply contDiff_const).clm_apply contDiff_const

theorem along (g : T → Form T) (h : ContDiff ℝ ∞ g) (u v w : T) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (s • u) v w) (fderiv ℝ g (t • u) u v w) t := by
  rw [← tensor_deriv (h.differentiable (by simp) _)]
  exact linear (component h v w) u t

theorem twice (h : ContDiff ℝ ∞ g) (u v w : T) :
    HasDerivAt (deriv (fun s : ℝ => g (s • u) v w)) (metricHess g u u v w) 0 := by
  have hs := component h v w
  rw [show deriv (fun s : ℝ => g (s • u) v w) =
      fun t : ℝ => fderiv ℝ (fun x => g x v w) (t • u) u from
        funext fun t => (linear hs u t).deriv]
  have hd := linear (hs.fderiv_right (m:=∞) (by simp)) u 0
  simpa only [zero_smul,map_zero,add_zero,metricHess] using! hd.clm_apply (hasDerivAt_const 0 u)

end NormalCurvature
end
end PolarHeat
