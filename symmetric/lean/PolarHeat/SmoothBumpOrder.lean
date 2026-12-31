/-
Order for the evolved smooth decreasing bump from the chamber energy law.
-/
import PolarHeat.EnergyComparison
import PolarHeat.ContinuousGradients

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

open Harmonic
variable {m : ℕ}

variable {σ : X → X ≃ᵢ X} {f : X → ℝ} {t : ℝ}

variable [MeasurableSpace V] [BorelSpace V] {a : ℝ → ℝ}
    (c : Ordered.Coordinates m V)

theorem Restricted.bump_order (p : PanelTests c.axes Λ Q) (ha : Continuous a)
    (ham : AntitoneOn a (Set.Ici 0))
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (radialAt (q.expo 0) a)) :
    Ordered.Compared c.axes (fun t => action μ K (radialAt (q.expo 0) a) t ∘ (q.expo ∘ q.J.axis)) := by
  let G := fun t => action μ K (radialAt (q.expo 0) a) t ∘ (q.expo ∘ q.J.axis)
  have hh : Chamber.Components c G := fun i => q.flat_continuous s k hf _
  obtain ⟨B⟩ := s.reflections
  have he := q.evolution s k B.point hf.continuous (radial_invariant B.s (q.expo 0) a)
  refine hh.compare ?_ (q.radial_energy s k c p ha).2
    (fun x hx => q.simple.free (p.free x ((c.inside_iff _).mp hx)))
    (fun t ht => (he.2.1 t ht).smooth)
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨m,hx,hφ,-⟩ := q.presentation s
  haveI := m.discrete
  haveI := m.full
  have h (x) (h : x ∈ Chamber.cell c) : G 0 x = a ‖x‖ := by
    have hr := Chamber.simplex_nearest p ((c.simplex_iff _).mpr (Chamber.cell_sub c h))
    change action μ K _ 0 ((q.expo ∘ q.J.axis) x) = _
    rw [action,if_pos rfl,radialAt,← hx,← hφ,m.M.distance m.T.mem,cell_dist.mp hr]
  exact fun _ hx => Chamber.initial_sign ham h hx
end
end PolarHeat.Riemann
