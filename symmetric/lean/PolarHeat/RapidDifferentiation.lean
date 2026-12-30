/-
Local uniform control permits differentiation of a rapid mode series throughout a coordinate neighborhood.
-/
import PolarHeat.RapidModes

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

variable {U : Rate E X → C(X,ℝ)} {u : X → ℝ} {x : X}

namespace Rapid
variable {D} (a : D.Rapid U) (s : Symmetric E X)
    (hh : ∀ x, HasSum (fun i => U i x) (u x)) (R : Reflections E X) (p : X)
include a s hh

include R in
theorem first_series :
    ∀ᶠ z in 𝓝 (chartAt E p p), DifferentiableAt ℝ (inChart E u p) z ∧
      HasSum (fun i => fderiv ℝ (inChart E (U i) p) z) (fderiv ℝ (inChart E u p) z) := by
  obtain ⟨K,hK⟩ := R.patch_exists p
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp hK
  let B := Metric.ball (chartAt E p p) δ
  have hx : B ∈ 𝓝 (chartAt E p p) := Metric.ball_mem_nhds _ hδ
  have hb : Summable (fun i => K^2 * (D.weight i * ‖U i‖)) := by
    simpa using (a.summable 1).mul_left (K^2)
  have hp (z) (hz : z ∈ B) : R.Patch p z K := hd hz
  refine (eventually_mem_set.mpr hx).mono (fun z hz => ?_)
  refine local_series (G := fun i => inChart E (U i) p)
    Metric.isOpen_ball (convex_ball (chartAt E p p) δ).isPreconnected hb
    (fun z _ => hh ((chartAt E p).symm z)) ?_ ?_ z hz
  · exact fun i z hz => ((hp z hz).smooth (smooth (a.mode i).1)).differentiableAt (by decide)
  exact fun i z hz => (hp z hz).first (smooth (a.mode i).1)
    (mul_nonneg (zero_le_one.trans (D.weight_ge i)) (norm_nonneg _))
    (D.distances s i (a.mode i))
end Rapid

end Decomposition

end
end PolarHeat.Riemann.Modes
