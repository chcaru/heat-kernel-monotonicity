/-
Exchange the initial functional and the evolved density by meeting at half time.
-/
import PolarHeat.WeakPropagation

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Geometry Metric Real
variable (v : ProbabilityVolume E μ)

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

variable {a b s : ℝ}

variable {k : StrongDual ℝ C(X,ℝ)} {B : ℝ → StrongDual ℝ C(X,ℝ)}
    (w : Evolution (generator E X) k B)
include ev v w

theorem Evolution.dual (hl : Positive l) (hk : Positive k) (ht : 0 < t) :
    l (Vary.pack (field E μ B) t) = k (Vary.pack (field E μ A) t) := by
  have h := half_pos ht
  have ha := ev.propagate v w hk h.le h
  have hb := w.propagate v ev hl h.le h
  rw [add_halves] at ha hb
  rw [← ha,← hb,ev.density v hl h,w.density v hk h]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  rw [ev.pack_field v hl h,w.pack_field v hk h]
  exact mul_comm _ _

end
end PolarHeat.Riemann.Diffusion
