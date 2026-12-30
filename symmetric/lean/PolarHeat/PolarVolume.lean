/-
Polar integration for every continuous invariant function and every normalized representative of flat Haar measure.
-/
import PolarHeat.RestrictEigen
import PolarHeat.JacobianTransport
import PolarHeat.VolumeTest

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

theorem polar_integral (hi : (R.orbit h x).RotInvariant f) :
    (∫ v, jac ((R.pair h x).roots hf) n v * f ((R.orbit h x).chart F v) ∂ν) =
      (∫ v, jac ((R.pair h x).roots hf) n v ∂ν) * ∫ y, f y ∂μ := by
  let q := R.orbit h x
  haveI := hv.1
  haveI := s.openPos hv
  obtain ⟨D⟩ := Modes.decompose s hv
  have hc : Continuous (q.chart F) :=
    (R.Exp_smooth h x).continuous.comp F.subtypeₗᵢ.continuous
  obtain ⟨T,ht⟩ := a.transport ((R.pair h x).roots hf) n hc
  rw [← ht f,D.mean_test s x T f]
  · simp only [ht,ContinuousMap.one_apply,mul_one]
  intro i he
  have hj : q.RotInvariant (D.part i f) := fun k => D.part_fixed i _ (hi k)
  have hm : D.part i f ∈ Modes.space E X i.1 := D.system i _
  rw [ht]
  exact a.vanish (R.central h x hf) hn
    (R.restrict_eigen h x hf (twice_smooth (Modes.smooth hm.1)) hj hm.2) he
end Reflections

end
end PolarHeat.Riemann
