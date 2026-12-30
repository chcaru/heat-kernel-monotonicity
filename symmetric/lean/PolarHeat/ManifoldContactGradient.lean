/-
At a critical contact all flat derivatives vanish at every good time.
-/
import PolarHeat.ManifoldRegularProfile
import PolarHeat.ContactTest

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Deck
variable {z v : V}
include q

open Real Geometry Module

variable {x : V}

theorem Restricted.contact_gradient (h : Contact Λ x) {t : ℝ} (ht : Good K t) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    fderiv ℝ (G t) x = 0 := by
  obtain ⟨g,_⟩ := q.presentation s
  haveI := g.discrete
  have hr := q.regular_profile s k
  exact h.gradient hr.1 (show t ∈ good Λ _ by rw [← hr.2]; exact ht)

theorem Restricted.contact_endpoint (hz : Nearest Λ x z) {t : ℝ} (ht : 0 < t) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    HasDerivAt (fun u : ℝ => G t (u • (x-z))) (fderiv ℝ (G t) x (x-z)) 1 := by
  have hr := (q.regular_profile s k).1
  exact (hr.periodic _ ht).endpoint ((hr.smooth _ ht).differentiable one_ne_zero x) hz.1
end
end PolarHeat.Riemann
