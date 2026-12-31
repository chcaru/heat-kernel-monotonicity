/-
A locally contracting map from a Riemannian manifold into a metric space is short for the intrinsic distance.
-/
import PolarHeat.LocalLengthBound

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Set Metric
variable [IsRiemannianManifold 𝓘(ℝ,E) X] {Y : Type} [MetricSpace Y]

namespace LocalCover

variable {f : X → Y}
include E
theorem Contracts.short (hf : Contracts f) (x y : X) :
    dist (f x) (f y) ≤ dist x y := by
  by_contra! ht
  have h : riemannianEDist 𝓘(ℝ,E) x y < edist (f x) (f y) := by
    rw [← IsRiemannianManifold.out,edist_dist,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt ht)).mpr ht
  obtain ⟨γ,ha,hb,hc,hl⟩ := exists_lt_of_riemannianEDist_lt h
  apply hl.not_ge
  simpa only [ha,hb] using hf.bound E hc

end LocalCover

end
end PolarHeat.Riemann
