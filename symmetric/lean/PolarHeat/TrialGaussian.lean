/-
Uniform global Gaussian upper bound from a single cutoff trial at a single pole.
-/
import PolarHeat.DiagonalScaling
import PolarHeat.PositiveKernel
import PolarHeat.HeatIsometry
import PolarHeat.SmoothSymmetries

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable [BorelSpace X]

variable {p : X} {m : ℝ}

open Real Metric

variable {R d C : ℝ}

variable {n : ℕ}

namespace LocalTrial
variable (h : LocalTrial E p u f d R C n) (k : HeatKernel E μ K)
include h k

omit [CompactSpace X] in
theorem uniform (s : Symmetric E X) :
    (∃ A : ℝ, 0 < A ∧ Tendsto (fun t => t^d * K t p p) (𝓝[>] (0:ℝ)) (𝓝 A)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y,
      |K t x y| ≤ exp ((ε - dist x y ^ 2) / (4*t)) := by
  haveI := s.compact
  haveI := s.connected
  haveI := s.manifold
  haveI := s.distance
  haveI := s.tensor
  obtain ⟨m,hm,a⟩ := h.initial k (s.fundamental k).2.1
  have hh : Capped K R := by
    apply capped_of_pow (C := (2*C+1)/m) (d := -d)
    filter_upwards [h.bound_at k a hm,self_mem_nhdsWithin] with t ht hp x y
    obtain ⟨e,he⟩ := s.transitive y p
    rw [(k.invariant E e k).2 t hp x y,← e.dist_eq x y,he]
    exact ht (e x)
  exact ⟨⟨1/m,by positivity,h.limit k a hm⟩,fun _ he => hh.global h.gap k he⟩
end LocalTrial
end
end PolarHeat.Riemann
