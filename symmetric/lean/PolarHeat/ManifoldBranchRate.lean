/-
Off-cut branch estimates in intrinsic flat coordinates of arbitrary period lattices.
-/
import PolarHeat.FlatKernelFacts
import PolarHeat.MidpointMixedRate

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

variable {K' : ℝ → V → ℝ}

theorem Restricted.branch_rate (hi : InCell Λ (mid z)) (hu : Single Λ (mid z))
    (hz : CentralValues Q z) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    (∀ v, Tendsto (fun t => (fderiv ℝ (log ∘ G t) (mid z) v + ⟪v,z⟫/(4*t) -
      ⟪curvature Q z,v⟫)/t) (𝓝[>] (0:ℝ)) (𝓝 (D v (correction Q G) (mid z)))) ∧
    (∀ u v, Tendsto (fun t => second (log ∘ G t) (mid z) u v + ⟪u,v⟫/(2*t))
      (𝓝[>] (0:ℝ)) (𝓝 (second (logAmp Q) (mid z) u v))) ∧
    ∀ v, ⟪v,z⟫ = 0 → Tendsto (fun t => second (G t) (mid z) v z / G t (mid z) +
      ‖z‖^2/(4*t) * ⟪curvature Q z,v⟫) (𝓝[>] (0:ℝ))
      (𝓝 (second (logAmp Q) (mid z) v z + ⟪curvature Q z,v⟫ * ⟪curvature Q z,z⟫ -
        ‖z‖^2/4 * D v (correction Q G) (mid z))) := by
  obtain ⟨a⟩ := q.interior s k _ hi hu
  have h := q.flat_facts s k
  exact ⟨a.log_one (fun _ ht => (h _ ht).1) (fun _ ht => (h _ ht).2.2) hz,
    a.log_two (fun _ ht => (h _ ht).2.2),fun _ => a.mixed_rate (fun _ ht => (h _ ht).1)
      (fun _ ht => (h _ ht).2.2) hz⟩
end
end PolarHeat.Riemann
