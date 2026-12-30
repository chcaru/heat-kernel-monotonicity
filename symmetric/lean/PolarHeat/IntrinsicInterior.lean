/-
Construct the straightened coefficients on each open intrinsic cell, including chamber walls.
-/
import PolarHeat.JacobiDimension
import PolarHeat.MatchedCoefficients
import PolarHeat.GeometricExpansion
import PolarHeat.AmplitudeGerm

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Geometry

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (s : Symmetric E X) (k : HeatKernel E μ K)
include s k

open PDE Module

theorem interior_at (a : F) (ha : InCell ((R.pair h x).periods hf) a)
    (hs : Single ((R.pair h x).periods hf) a) :
    Nonempty (InteriorAt ((R.pair h x).roots hf) a (onFlat (R.metricRoots h x hf).T K)) := by
  obtain ⟨g,U,w,hw,he⟩ := R.off_expansion h x hf s k a ha hs
  obtain ⟨m,hm⟩ := exists_nat_gt (max (halfDim (TangentSpace 𝓘(ℝ,E) x)) 4)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hm
  obtain ⟨p⟩ := he m h₁
  obtain ⟨c⟩ := PulsePolynomial.exists_approx w.normalized (m+3)
  have e : exponent ((R.pair h x).roots hf) = halfDim (TangentSpace 𝓘(ℝ,E) x) := by
    unfold exponent halfDim
    rw [← ((R.pair h x).frame hf).dimension]
    rfl
  refine ⟨(fun t (z : F) => approx g (m+3+1) t z),m,by exact_mod_cast h₂,?_,
    c.pre F.subtypeₗᵢ,?_⟩
  · rw [e];exact p
  simpa only [approx_zero] using R.principal_germ h x hf w a hw
end Reflections

end
end PolarHeat.Riemann
