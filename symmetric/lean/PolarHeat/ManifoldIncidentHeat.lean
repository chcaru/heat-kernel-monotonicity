/-
The canonical heat profile has all affine incident symmetries on every actual maximal flat.
-/
import PolarHeat.IncidentHeat
import PolarHeat.RestrictedCorrection
import PolarHeat.RootInvariance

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

open Stratum

theorem Restricted.affine_heat (a : V) :
    AffineHeat Q (fun t z => K t (q.expo 0) (q.expo (q.J.axis z))) a := by
  haveI := s.compact
  obtain ⟨g,hp,hc,hg,-,hu⟩ := q.presentation s
  have he : (fun t z => K t (q.expo 0) (q.expo (q.J.axis z))) = onFlat g.T K := by
    funext t z
    rw [onFlat,hp,hc]
    rfl
  rw [he]
  haveI := k.volume.1
  obtain ⟨p⟩ := (hu k).spectral
  exact affine_of hg.central a (p.spectrum g.D).periodic
    (fun _ ht i => g.invariant (s.canonical k) hg.central i ht)

omit k [MeasurableSpace X] [BorelSpace X] in
lemma Restricted.finite_incident (a : V) : Finite (Stratum.stabilizer Q a) := by
  haveI := s.compact
  obtain ⟨g,-,-,hg,-⟩ := q.presentation s
  haveI := g.discrete
  haveI := g.full
  haveI := Harmonic.group.finite hg.central
  exact incident_finite a
end
end PolarHeat.Riemann
