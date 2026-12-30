/-
The metric spectral resolution agrees with every classical kernel of the manifold.
-/
import PolarHeat.IntrinsicDirichlet
import PolarHeat.SpectralMotion
import PolarHeat.SymmetricKernel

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

def resolution : Resolution D.heat D.Fiber where
  rate i := i.1
  ev := D.evaluation
  nonneg := nonneg
  finite := D.count.finite D.law
  expansion t ht x y := by
    refine (D.heat_sum ht x y).congr_fun fun i => ?_
    rw [D.gram,Complex.ofReal_re]

theorem geometry (s : Symmetric E X) : D.resolution.Geometry μ where
  distinct := Subtype.val_injective
  real i x y := by
    change (Inner.inner ℂ (D.evaluation i x) (D.evaluation i y)).im = 0
    rw [D.gram,Complex.ofReal_im]
  dirichlet i := D.dirichlet i s

variable {K : ℝ → X → X → ℝ}

theorem resolution_of (s : Symmetric E X) (v : ProbabilityVolume E μ)
    (k : HeatKernel E μ K) : ∃ d : Resolution K D.Fiber, d.Geometry μ := by
  let d : Resolution K D.Fiber := { D.resolution with
    expansion := fun t ht x y => by
      rw [k.unique (D.classical s v) ht]
      exact D.resolution.expansion t ht x y }
  exact ⟨d,⟨(D.geometry s).toRealLevels.distinct,(D.geometry s).real⟩,(D.geometry s).dirichlet⟩

end Decomposition

end
end PolarHeat.Riemann.Modes
