/-
Intrinsic diagonal asymptotic and Gaussian upper bound on compact symmetric manifolds.
-/
import PolarHeat.ExponentialTrial
import PolarHeat.TrialGaussian
import PolarHeat.IntrinsicExponential

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable {K : ℝ → X → X → ℝ}

open Geometry Real

/-- Diagonal normalization (one constant for all poles) and the uniform
small-time Gaussian upper bound for every classical heat kernel. -/
theorem Symmetric.gaussian (s : Symmetric E X) (k : HeatKernel E μ K) :
    (∃ A : ℝ, 0 < A ∧ ∀ x, Tendsto (fun t => t^((Module.finrank ℝ E : ℝ)/2) * K t x x)
      (𝓝[>] (0:ℝ)) (𝓝 A)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y,
      |K t x y| ≤ exp ((ε - dist x y ^ 2) / (4*t)) := by
  haveI := s.compact
  haveI := s.connected
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨H,h₁,h₂,h₃,b,h⟩ := s.model
  obtain ⟨R⟩ := s.reflections
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  obtain ⟨n,hn⟩ := exists_nat_gt (halfDim (TangentSpace 𝓘(ℝ,E) p))
  obtain ⟨g,U,χ,r,C,_,_,_,ht⟩ := R.trials h p n hn
  obtain ⟨⟨A,hA,ha⟩,hu⟩ := ht.uniform k s
  refine ⟨⟨A,hA,fun x => ?_⟩,hu⟩
  obtain ⟨e,he⟩ := s.transitive p x
  refine ha.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hp
  rw [(k.invariant E e k).2 t hp p p,he]
  rfl
end
end PolarHeat.Riemann
