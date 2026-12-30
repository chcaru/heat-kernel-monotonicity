/-
Record positivity, evenness and twice differentiability for the ordinary heat kernel in restricted coordinates.
-/
import PolarHeat.RestrictedInterior
import PolarHeat.GaussianInput
import PolarHeat.SheetRegular
import PolarHeat.CompactPositivity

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

theorem Restricted.flat_facts :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    ∀ t, 0 < t → ContDiff ℝ 2 (G t) ∧ Function.Even (G t) ∧ ∀ w, 0 < G t w := by
  haveI := s.compact
  haveI := s.distance
  haveI := s.tensor
  haveI := s.manifold
  haveI := k.volume.1
  obtain ⟨g,ha,he,_,_,hp⟩ := q.presentation s
  obtain ⟨d⟩ := (hp k).spectral
  have hq := (d.spectrum g.D).regular.2
  intro G t ht
  have hG : G t = onFlat g.T K t := by
    funext w
    rw [onFlat,he,ha]
    rfl
  refine ⟨hG.symm ▸ hq.smooth t ht,?_,fun _ => k.positive ht _ _⟩
  have hr := (s.canonical k).invariant
  rw [hG]
  intro x
  have a := hr (g.T.rev 0) t ht (g.T.chart 0) (g.T.chart x)
  rw [g.T.reversed,g.T.reversed,zero_add,sub_zero,zero_sub,g.M.center _ _ g.T.mem] at a
  exact a
end
end PolarHeat.Riemann
