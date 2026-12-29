/-
Compactness gives a uniform radius for uniqueness of all short minimizing segments and continuations.
-/
import PolarHeat.DistanceDetection
import PolarHeat.LocalFlats

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


include E in
theorem short_unique [CompactSpace X] : ∃ r > 0, ShortUnique X r := by
  choose W ho hw hd using fun x : X => Join.detect (E := E) x
  obtain ⟨r,hr,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hw x⟩)
  refine ⟨r,hr,⟨?_,?_⟩⟩
  · intro a b p q hab hp hq he
    obtain ⟨i,hi⟩ := h a trivial
    have ha := hi (Metric.mem_ball_self hr)
    have hm {c : X} (hc : dist a c < r) : c ∈ W i :=
      hi (Metric.mem_ball.mpr (by rw [dist_comm]; exact hc))
    exact (hd i).between ha (hm hab) (hm (by linarith [dist_nonneg (x := p) (y := b)]))
      (hm (by linarith [dist_nonneg (x := q) (y := b)])) hp hq he
  intro a b p q d hd' hab hp hep hq heq
  obtain ⟨i,hi⟩ := h b trivial
  have hb := hi (Metric.mem_ball_self hr)
  have hm {c : X} (hc : dist b c = d) : c ∈ W i :=
    hi (Metric.mem_ball.mpr (by rw [dist_comm,hc]; linarith))
  exact (hd i).beyond (hm ((dist_comm b a).trans hab)) hb (hm hp) (hm hq) hab hp hep hq heq

end
end PolarHeat.Riemann
