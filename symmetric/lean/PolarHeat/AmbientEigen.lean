/-
Recover the whole manifold eigenfunction from a continuous extension by testing every orthogonal rate.
-/
import PolarHeat.PolarVolume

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

open SymmetricPair Geometry PDE Harmonic Modes
variable {f g : C(X,ℝ)} {r : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (s : Symmetric E X) (hv : ProbabilityVolume E μ)
    [MeasurableSpace F] [BorelSpace F] {ν : Measure F} [IsProbabilityMeasure ν]
    {B : Set F} {n : (R.pair h x).Root F → ℕ}
    (a : Average ((R.pair h x).periods hf) ν B) (hn : Natural ((R.pair h x).roots hf) n)
include s hv a hn

theorem ambient_eigen (hi : (R.orbit h x).RotInvariant f)
    (he : RadialEigen ((R.pair h x).roots hf) ((R.pair h x).periods hf) r
      (f ∘ (R.orbit h x).chart F)) : f ∈ Modes.space E X r := by
  haveI : Nonempty X := ⟨x⟩
  haveI := hv.1
  haveI := s.openPos hv
  obtain ⟨D⟩ := Modes.decompose s hv
  apply D.isolated
  intro i hi'
  let q := R.orbit h x
  let P := D.part i f
  have hj : q.RotInvariant P := fun k => D.part_fixed i _ (hi k)
  have hm : P ∈ Modes.space E X i.1 := D.system i _
  have hu : q.RotInvariant (P * f : C(X,ℝ)) := by
    intro k y
    exact congrArg₂ (· * ·) (hj k y) (hi k y)
  have h₁ := R.restrict_eigen h x hf (twice_smooth (Modes.smooth hm.1)) hj hm.2
  apply mul_left_cancel₀ (a.jacobian_mass (R.central h x hf) n).ne'
  rw [mul_zero]
  change _ * ∫ y, (P * f) y ∂μ = _
  rw [← R.polar_integral h x hf s hv a hn hu]
  simp only [ContinuousMap.mul_apply,← mul_assoc]
  exact a.eigen_integral (R.central h x hf) hn h₁ he hi'
end Reflections

end
end PolarHeat.Riemann
