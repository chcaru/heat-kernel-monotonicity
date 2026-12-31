/-
Uniform exponential bound in every orthonormal frame, including at the cut locus.
-/
import PolarHeat.DistantDerivatives
import PolarHeat.ScalarMultilinear
import PolarHeat.CompactHeatSmooth

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]

open MeasureTheory Real Levi

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {K : ℝ → X → X → ℝ}

theorem HeatKernel.tensor_bound (k : HeatKernel E μ K) (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y x : X, ∀ {ι : Type} [Fintype ι]
      (a : OrthonormalBasis ι ℝ (TangentSpace 𝓘(ℝ,E) x)),
      Real.sqrt (∑ v : Fin n → ι, tensor (K t y) x (a ∘ v)^2) ≤
        exp ((δ - dist y x^2)/(4*t)) := by
  filter_upwards [k.distant n δ hd,self_mem_nhdsWithin] with t ht h y x ι _ a
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (K t y) :=
    (k.smooth_endpoints t h).comp (contMDiff_const.prodMk contMDiff_id)
  rw [← tensor_norm hs x n]
  exact ht y x

end
end PolarHeat.Riemann
