/-
Identify shifted polar powers with the ordinary manifold projections using the Jacobian and the Green identity.
-/
import PolarHeat.ShiftedPolarTest
import PolarHeat.RapidPowers
import PolarHeat.AmbientEigen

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

set_option maxHeartbeats 450000 in
theorem shifted_projection [IsProbabilityMeasure μ] (D : Modes.Decomposition E μ) (i : Modes.Rate E X)
    (hi : (R.orbit h x).RotInvariant f) (hj : (R.orbit h x).RotInvariant g)
    (he : SmoothFlat ((R.pair h x).roots hf) ((R.pair h x).periods hf)
      (f ∘ (R.orbit h x).chart F))
    (hg : g ∘ (R.orbit h x).chart F =
      shiftedOp ((R.pair h x).roots hf) (f ∘ (R.orbit h x).chart F)) :
    D.part i g = (i.1 + 1) • D.part i f := by
  haveI := s.openPos hv
  obtain ⟨T,ht⟩ := D.part_continuous i
  rw [← ht,← ht,← map_smul,← sub_eq_zero,← map_sub,ht]
  let q := R.orbit h x
  let u := g - (i.1 + 1) • f
  have hu : q.RotInvariant u := by
    intro k y
    exact congrArg₂ (· - ·) (hj k y) (congrArg ((i.1 + 1) * ·) (hi k y))
  apply D.part_zero
  let P := D.part i u
  have hp : q.RotInvariant P := fun k => D.part_fixed i _ (hu k)
  have hm : P ∈ Modes.space E X i.1 := D.system i _
  have hz : q.RotInvariant (P * u : C(X,ℝ)) := fun k y => congrArg₂ (· * ·) (hp k y) (hu k y)
  have h₁ := R.restrict_eigen h x hf (twice_smooth (Modes.smooth hm.1)) hp hm.2
  apply mul_left_cancel₀ (a.jacobian_mass (R.central h x hf) n).ne'
  rw [mul_zero]
  change _ * ∫ y, (P * u) y ∂μ = _
  rw [← R.polar_integral h x hf s hv a hn hz]
  have h₂ := a.pair_residual (R.central h x hf) hn h₁ he
  rw [← hg] at h₂
  simpa only [ContinuousMap.mul_apply,u,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_eq_mul,Function.comp_apply,← mul_assoc] using h₂
end Reflections

end
end PolarHeat.Riemann
