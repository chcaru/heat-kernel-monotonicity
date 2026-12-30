/-
The classical heat kernel on every compact connected globally symmetric Riemannian manifold.
-/
import PolarHeat.DampedModes
import PolarHeat.SpectralInitial
import PolarHeat.HeatIdentify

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

theorem solves (s : Symmetric E X) (f : C(X,ℝ)) :
    Solution E (action μ D.heat f) where
  continuous := by
    haveI := s.connected
    exact D.strip f
  twice t ht x := (D.spatial s f ht x).twice
  equation t ht x := by
    refine (D.time_derivative f ht x).congr_deriv ?_
    have hs := laplacian_series (F := fun i => ⇑(D.damped f t i)) (D.spatial s f ht x)
    refine Eq.trans (tsum_congr fun i => ?_) hs.tsum_eq
    rw [neg_mul,← D.damped_apply,← (D.damped_mode f t i).2 x,neg_neg]

theorem classical (s : Symmetric E X) (v : ProbabilityVolume E μ) :
    HeatKernel E μ D.heat :=
  ⟨v,fun _ ht => D.heat_continuous ht,fun f hf => D.solves s ⟨f,hf⟩⟩

end Decomposition

end
end PolarHeat.Riemann.Modes

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

/-- Existence with the usual normalized Riemannian volume and uniqueness for
all positive times. There is no input of spectral, heat or volume data. -/
theorem Symmetric.kernel (s : Symmetric E X) :
    (∃ (ν : Measure X) (K : ℝ → X → X → ℝ), HeatKernel E ν K) ∧
    ∀ (ν η : Measure X) (K L : ℝ → X → X → ℝ), HeatKernel E ν K → HeatKernel E η L →
      ν = η ∧ ∀ t, 0 < t → K t = L t := by
  haveI := s.compact
  haveI := s.connected
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨ν,hv⟩ := Volume.probability_exists E X
  haveI := hv.1
  haveI := s.openPos hv
  obtain ⟨D⟩ := Modes.decompose s hv
  exact ⟨⟨ν,D.heat,D.classical s hv⟩,fun _ _ _ _ h h' => h.identify h'⟩
end
end PolarHeat.Riemann
