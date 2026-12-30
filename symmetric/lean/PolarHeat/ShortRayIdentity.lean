/-
Short radial interpolation is independent of the chosen translating isometry.
-/
import PolarHeat.ShortComposition
import PolarHeat.SmallMotion

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {a : X} {F : Submodule ℝ T} (h : M.Flat F)

open Set Function
open scoped unitInterval
namespace Normal
variable {q} (d : q.Normal)

theorem stationary_ray {v w : T} (hu : U ∈ M.G) (hv : V ∈ M.G)
    (he : q.move U q.o = q.move V q.o)
    (hf : q.move U (q.exp v) = q.move V (q.exp w))
    (hs : ‖v‖ < d.r) (ht : ‖w‖ < d.r) (s : ℝ) :
    q.move U (q.exp (s • v)) = q.move V (q.exp (s • w)) := by
  have hk : star V * U ∈ M.K := by
    refine ⟨M.mul (M.inv hv) hu,?_⟩
    rw [← q.center,← q.action (M.mul (M.inv hv) hu),q.mul (M.inv hv) hu,he,q.inverse hv]
  have hl : M.action (star V*U) v = w := by
    apply d.inj (by rw [M.action_norm hk]; exact hs) ht
    rw [← q.image,← q.image,q.natural hk,q.mul (M.inv hv) hu,hf,q.inverse hv]
  apply (q.move (star V)).injective
  rw [← q.mul (M.inv hv) hu,q.inverse hv,← q.natural hk,map_smul,hl]

abbrev Ball (r : ℝ) := ↥(Metric.closedBall (0:T) r)

def evalRay (q : M.Orbit X) (u v : T) (t : I) := q.move (M.travel u) (q.exp ((t:ℝ) • v))

end Normal
end Orbit
end SymmetricPair
end
end PolarHeat
