/-
Spatial C² and termwise derivatives of spectrally summable families.
-/
import PolarHeat.SeriesLaplacian
import PolarHeat.ModeLipschitz
import PolarHeat.ModeHessian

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
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

variable {U : Rate E X → C(X,ℝ)} {u : X → ℝ}

theorem series (s : Symmetric E X) (hf : ∀ i, U i ∈ space E X i.1)
    (hh : ∀ x, HasSum (fun i => U i x) (u x))
    (hb : Summable (fun i => D.weight i ^ 2 * ‖U i‖)) (x : X) :
    JetSum (fun i => inChart E (U i) x) (inChart E u x) (chartAt E x x) := by
  obtain ⟨R⟩ := s.reflections
  obtain ⟨K,hK⟩ := R.patch_exists x
  refine jet_sum (hb.mul_left (K^2)) (hb.mul_left (2*K^4))
    (fun z => hh ((chartAt E x).symm z)) ?_
  filter_upwards [hK] with z hz i
  have hd := D.distances s i (hf i)
  have hs := smooth (hf i).1
  have hm := D.weight_ge i
  have hp := zero_le_one.trans hm
  exact ⟨hz.smooth hs,(hz.first hs (by positivity) hd).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by nlinarith : D.weight i ≤ D.weight i ^ 2) (norm_nonneg _))
    (sq_nonneg _)),by
      rw [← mul_assoc]
      exact hz.second_bound (D.stable i) (hf i) hm (fun _ h => D.distances s i h)⟩

end Decomposition

end
end PolarHeat.Riemann.Modes
