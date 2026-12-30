/-
Rigidity of finite linear combinations of spatial derivatives of the compact heat kernel from its defining Cauchy problem.
-/
import PolarHeat.CompactHeatSmooth
import PolarHeat.CompactJetRigidity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

variable {ι : Type} [Fintype ι] (c : ι → ℝ) (p q : ι → TestJet E X)

theorem compact_rigidity :
    let f := fun t => ∑ i, c i * (p i).mixed (q i) (K t)
    AnalyticOnNhd ℝ f (Set.Ioi 0) ∧
    (((∃ᶠ t in atTop, f t = 0) ∨ ∃ b : ℝ, 0 < b ∧ ∃ᶠ t in 𝓝[≠] b, f t = 0) →
      ∀ t, 0 < t → f t = 0) ∧
    ((¬ ∀ t, 0 < t → f t = 0) → (∀ᶠ t in atTop, f t < 0) ∨ ∀ᶠ t in atTop, 0 < f t) :=
  k.jet_rigidity k.balance k.smooth_endpoints c p q

end HeatKernel
end
end PolarHeat.Riemann
