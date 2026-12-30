/-
The two radial identities and the strict short-time limit give finite exceptions by spectral rigidity.
-/
import PolarHeat.CutSign
import PolarHeat.ManifoldCutSlopes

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

variable {H : Submodule ℤ V} {i j : ι} {ξ : V}

theorem Restricted.cut_finite (hz : Outside Λ H z) (hq : compactPeriods Q Λ ≤ H)
    (hi : touched Q z i) (hl : 2 * ‖Deck.part Q z i‖^2 < ‖z‖^2) :
    {t | Good K t}.Finite := by
  haveI := s.compact
  obtain ⟨g,ha,he,_,_,hp⟩ := q.presentation s
  haveI := k.volume.1
  obtain ⟨p⟩ := (hp k).spectral
  have h := p.spectrum g.D
  have heq : onFlat g.T K = fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w)) := by
    funext t w
    rw [onFlat,ha,he]
    rfl
  have hr := h.regular.1
  have hb := h.times
  rw [heq] at hr hb
  change (timesOf K).Finite
  rw [hb]
  refine hr.test (x := cutPoint z (Deck.part Q z i)) (v := z-Deck.part Q z i) ?_ ?_
  · intro t ht
    apply (q.cut_slopes s k hz hq hi hl ht.1).2.2.2
    rw [← hb] at ht
    exact ht
  exact (q.cut_negative s k hz hq hi hl).mono (fun _ h => h.ne)
end
end PolarHeat.Riemann
