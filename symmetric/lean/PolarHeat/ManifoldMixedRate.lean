/-
Finite part of the transverse Hessian on a periodic bisector, without any good-time hypothesis.
-/
import PolarHeat.CoverFiniteTerm
import PolarHeat.SeparateMidpoint
import PolarHeat.MidpointTransversal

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

theorem Restricted.mixed_rate (hz : z ≠ 0)
    (h : ∀ y, Nearest Λ (mid z) y ↔ y = 0 ∨ y = z)
    (hm : InCell (corootSpan Q) z) (hv : ⟪v,z⟫ = 0) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    ∃ r : ℝ, Tendsto (fun t => second (G t) (mid z) v z / G t (mid z) +
      ‖z‖^2/(4*t) * ⟪curvature Q z,v⟫) (𝓝[>] (0:ℝ)) (𝓝 r) := by
  obtain ⟨g,_,_,hc,_,_⟩ := q.presentation s
  obtain ⟨τ,_,W,tr⟩ := q.midpoint_transversal s
  have hr := cell_labels hc.central.periods ((h z).mpr (Or.inr rfl)).1 hm
  have hn := Bisector.separates hz ((h 0).mpr (Or.inl rfl)) hm
  exact q.cover_rate s k h hn tr hr le_sup_left hv
end
end PolarHeat.Riemann
