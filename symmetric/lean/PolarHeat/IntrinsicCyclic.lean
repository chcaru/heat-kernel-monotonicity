/-
The normalized spectrum of the classical kernel and the cyclic table for any matching presentation.
-/
import PolarHeat.CyclicTable
import PolarHeat.IntrinsicPolarSpectrum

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

theorem Restricted.bands :
    ∃ (τ : Type) (D : Spectrum V τ), Harmonic.Law Λ Q D ∧ (∀ x, D.layer 0 x = 1) ∧
      ∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v := by
  letI := s.compact
  obtain ⟨g,h₀,he,c,a,h⟩ := q.presentation s
  letI := g.discrete
  letI := g.full
  obtain ⟨τ,D,d,hD⟩ := a.bands c.central (s.canonical k)
  haveI := (h k).probability
  obtain ⟨l⟩ := (h k).spectral
  refine ⟨τ,D,d,D.normalized g.T.pole l.kernel hD,fun t ht v => ?_⟩
  have hp := hD t ht _ _ g.T.mem v
  rw [h₀,he] at hp
  exact hp

open TypeA

theorem Restricted.cyclic {n : ℕ} {e : Fin n → V} {r m : ℝ} (h : TypeA.Family r m e Q) :
    let d := TypeA.index e Λ
    ∃ (τ : Type) (D : Spectrum V τ), Harmonic.Law Λ Q D ∧ (∀ x, D.layer 0 x = 1) ∧
      (∀ t, 0 < t → ∀ v, K t (q.expo 0) (q.expo (q.J.axis v)) = D.profile t v) ∧
      ((SmallDegree n d ∧ TypeA.Leading D (single n r m d) (fun x => (elementary r e d x).re)) ∨
       (LargeDegree n d ∧ TypeA.Leading D (highest n r m) (fun x => ‖elementary r e 1 x‖^2))) := by
  obtain ⟨τ,D,law,h₀,hp⟩ := q.bands s k
  exact ⟨τ,D,law,h₀,hp,h.terms law⟩
end
end PolarHeat.Riemann
