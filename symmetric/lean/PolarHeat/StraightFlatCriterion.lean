/-
Preservation of all affine lines with their speeds characterizes a Euclidean flat map.
-/
import PolarHeat.AllShortRays
import PolarHeat.SmoothFlatMap

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → X} {x : X} {S : Set X}

open Metric Set

attribute [local instance] tangentFinite

variable (s : Symmetric E X)
include s

def Straight (f : V → X) := ∀ a v, Geodesic ‖v‖ (fun t : ℝ => f (t • v + a))

theorem Symmetric.flat_iff : FlatMap f ↔ Straight f := by
  refine ⟨fun h a v => (h.shift a).ray v,fun h => ?_⟩
  letI := s.manifold
  letI := s.tensor
  letI := s.distance
  letI := s.compact
  obtain ⟨H,h₁,h₂,h₃,b,hb⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨r,hr,ht⟩ := R.short_distance hb (f 0)
  intro w
  refine ⟨r/2,half_pos hr,fun u hu v hv => ?_⟩
  have he : ‖u-v‖ < r := by
    rw [← dist_eq_norm]
    rw [mem_ball] at hu hv
    exact (dist_triangle_right u v w).trans_lt (by linarith)
  simpa [dist_comm] using ht _ _ (h v (u-v)) he

end
end PolarHeat.Riemann
