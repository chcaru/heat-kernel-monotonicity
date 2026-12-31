/-
Every complete local Euclidean immersion is the exponential of a linear isometry.
-/
import PolarHeat.ScaledPlane
import PolarHeat.EntirePlane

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

open Metric Set Riemann
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : M.Orbit X} {f : W → X} {u v : W} {r t : ℝ} {d : q.Normal}

namespace Plane
variable (p : Plane d f r)
include p

variable [FiniteDimensional ℝ T]

theorem exponential (hf : FlatMap f) :
    ∃ A : W →ₗᵢ[ℝ] T, ∀ v, f v = q.exp (A v) := by
  obtain ⟨A,he⟩ := p.linear
  refine ⟨A,fun v => ?_⟩
  have hh := q.ray (A v)
  rw [A.norm_map] at hh
  have hc : Continuous (fun t : ℝ => t • v) := by fun_prop
  have hm := (hc.tendsto 0).eventually (isOpen_ball.mem_nhds
    (show (0:ℝ) • v ∈ ball 0 r by simpa using p.pos))
  have h := (hf.ray v).continue hh q.sym (by simp [p.base,q.zero]) (by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
    rw [← map_smul,he _ ht,(p.lifted ht).1])
  simpa using h

end Plane
end Orbit
end SymmetricPair
end
end PolarHeat
