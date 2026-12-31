/-
Point-source limit of the evolution and each spatial derivative along any smooth parametrization.
-/
import PolarHeat.SeedDerivatives
import PolarHeat.SmoothBumpOrder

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

omit [FiniteDimensional ℝ V] in
theorem Symmetric.seed_limit (x : X) {φ : V → X} (hφ : ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ φ)
    (ht : 0 < t) (z v : V) :
    Tendsto (fun r => action μ K (Seed.data μ x r) t (φ z)) (𝓝[>] 0) (𝓝 (K t x (φ z))) ∧
    Tendsto (fun r => fderiv ℝ (action μ K (Seed.data μ x r) t ∘ φ) z v)
      (𝓝[>] 0) (𝓝 (fderiv ℝ (K t x ∘ φ) z v)) := by
  haveI := s.compact
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  let F := k.sectionAt t ∘ φ
  have hf : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.mp ((k.smooth_rows ht).comp hφ)
  have he : K t x ∘ φ = fun y => F y x := by
    funext y
    exact (k.balance t ht x (φ y)).trans (k.section_apply ht _ _).symm
  constructor
  · simp_rw [Seed.acts k ht,Function.comp_apply,k.balance t ht x (φ z)]
    rw [← k.section_apply ht]
    exact Seed.tends k _ _
  · rw [he]
    simp_rw [Seed.acts k ht]
    exact Seed.jet k x (hf.differentiable (by simp) z) v
end
end PolarHeat.Riemann
