/-
Symmetry, strict positivity, the Markov law and analyticity for every classical kernel.
-/
import PolarHeat.SymmetricKernel
import PolarHeat.ClassicalPositivity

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

def seriesAt (x y : X) : HeatSeries (Rate E X) where
  rate i := i.1
  coeff i := D.kernel i x y
  nonneg := nonneg
  finite := D.count.finite D.law
  summable _ ht := (D.heat_sum ht _ _).summable

theorem analytic (x y : X) :
    AnalyticOnNhd ℝ (fun s => D.heat s x y) (Set.Ioi (0:ℝ)) :=
  (D.seriesAt x y).analytic

omit [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] in
theorem symmetric (t : ℝ) (x y : X) : D.heat t x y = D.heat t y x :=
  tsum_congr fun i => by rw [D.symm i]

theorem markov (s : Symmetric E X) (v : ProbabilityVolume E μ) :
    Walk.Kernel μ D.heat := by
  haveI := s.connected
  have k := D.classical s v
  exact ⟨fun _ ht => k.strict_positive (fun t _ => D.symmetric t) D.analytic ht,
    k.continuous,fun _ ht => k.unit ht,fun _ ht _ hu => k.law ht hu⟩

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

theorem Symmetric.fundamental (s : Symmetric E X)
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K) :
    Walk.Kernel μ K ∧ (∀ t, 0 < t → ∀ x y, K t x y = K t y x) ∧
      ∀ x y, AnalyticOnNhd ℝ (fun t => K t x y) (Set.Ioi (0:ℝ)) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  haveI := k.volume.1
  haveI := k.support
  obtain ⟨D⟩ := Modes.decompose s k.volume
  have h {t} (ht : 0 < t) := k.unique (D.classical s k.volume) ht
  refine ⟨⟨fun t ht x y => ?_,k.continuous,fun _ ht => k.unit ht,fun _ ht _ hu => k.law ht hu⟩,
    fun t ht x y => ?_,?_⟩
  · rw [h ht]
    exact (D.markov s k.volume).pos t ht x y
  · rw [h ht]
    exact D.symmetric t x y
  intro x y t ht
  exact (D.analytic x y t ht).congr (by
    filter_upwards [lt_mem_nhds (show 0 < t from ht)] with u hu
    rw [h hu])
end
end PolarHeat.Riemann
