/-
Every signed permutation of the cube presentation acts on the canonical heat kernel.
-/
import PolarHeat.CubeNormalizer
import PolarHeat.IntrinsicExtra
import PolarHeat.RestrictedOrder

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

include q
open Harmonic
variable {τ : Type} {D : Spectrum V τ} {x z : V}

open ClassicalType ClassicalType.Spheres
variable {n : ℕ} {r u : ℝ} {f : Fin (n+1) → V} {i j : Fin (n+1)}

theorem Restricted.of_positive (h : PositiveForm Q Λ) : Strict K := by
  haveI := s.compact
  haveI := k.volume.1
  obtain ⟨g,-,-,-,-,d⟩ := q.presentation s
  obtain ⟨p⟩ := s.resolved k
  exact h.order (p.spectrum g.D) (d k).polar

theorem Restricted.cube_symmetry (h : CubeList Q (rescale r ∘ f)) (hl : Λ = cube f)
    {T : V ≃ₗᵢ[ℝ] V} (ht : SignedAxes f T) :
    ∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis (T v))) =
      K t (q.expo 0) (q.expo (q.J.axis v)) := by
  obtain ⟨g,-,-,hg,-⟩ := q.presentation s
  apply (q.extra s k T _).2.1
  subst Λ
  exact cube_extra hg.central.toSimple q.J.rank h ht
end
end PolarHeat.Riemann
