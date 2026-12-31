/-
When the endpoint differentials separate the points of a neighborhood, any two minimizing segments there with common endpoints agree.
-/
import PolarHeat.DistanceDetection
import PolarHeat.LocalMetricGeodesic
import PolarHeat.LocalFlats

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace unitInterval

namespace PolarHeat.Riemann
noncomputable section
open Geometry Geometry.IntervalChart Metric

variable {X : Type} [MetricSpace X] {γ η : ℝ → X} {d t : ℝ}

namespace Join

lemma Detect.segments {V : Set X} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {a : B → X} {b : X → B} (h : Detect a b V)
    (hγ : Segment γ) (hη : Segment η) (f : Set.MapsTo γ I V) (g : Set.MapsTo η I V)
    (h₀ : γ 0 = η 0) (h₁ : γ 1 = η 1) : Set.EqOn γ η I := by
  intro t ht
  have hh : (0:ℝ) ∈ I := by simp
  have hk : (1:ℝ) ∈ I := by simp
  refine h.between (f hh) (f hk) (f ht) (g ht) (hγ.between ht hk ht.2) ?_ ?_
  · rw [h₀,h₁]
    exact hη.between ht hk ht.2
  rw [hγ 0 hh t ht,h₀,h₁,hη 0 hh t ht]

end Join

end
end PolarHeat.Riemann
