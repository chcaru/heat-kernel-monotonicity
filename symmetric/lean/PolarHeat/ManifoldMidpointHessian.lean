/-
The Hessian identity at every positive time in the original manifold coordinates.
-/
import PolarHeat.BisectorRigidity
import PolarHeat.IntrinsicSeparation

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

theorem Restricted.midpoint_hessian (hi : ArbitrarilyLate K)
    (h : ∀ y, Nearest Λ (mid z) y ↔ y = 0 ∨ y = z)
    (hv : ⟪v,z⟫ = 0) (t : ℝ) (ht : 0 < t) :
    second (fun w => K t (q.expo 0) (q.expo (q.J.axis w))) (mid z) v z = 0 := by
  haveI := s.compact
  haveI := k.volume.1
  obtain ⟨g,ha,he,_,_,hp⟩ := q.presentation s
  haveI := g.discrete
  obtain ⟨d⟩ := (hp k).spectral
  have hq := d.spectrum g.D
  have hh := late_iff.mp hi
  rw [hq.times] at hh
  have H := Bisector.hessian h hq.regular.2 hh hv t ht
  unfold onFlat at H
  rw [ha,he] at H
  exact H
end
end PolarHeat.Riemann
