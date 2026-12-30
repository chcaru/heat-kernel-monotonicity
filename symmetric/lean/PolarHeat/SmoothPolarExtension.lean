/-
Iterate the smooth shifted polar operator to prove smoothness of the descended function on the manifold.
-/
import PolarHeat.ShiftedProjection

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

set_option maxHeartbeats 560000 in
theorem polar_powers [IsProbabilityMeasure μ] (D : Modes.Decomposition E μ)
    (hi : (R.orbit h x).RotInvariant f)
    (he : SmoothFlat ((R.pair h x).roots hf) ((R.pair h x).periods hf)
      (f ∘ (R.orbit h x).chart F)) (k : ℕ) :
    ∃ g : C(X,ℝ), (R.orbit h x).RotInvariant g ∧
      SmoothFlat ((R.pair h x).roots hf) ((R.pair h x).periods hf)
        (g ∘ (R.orbit h x).chart F) ∧
      ∀ i : Modes.Rate E X, D.part i g = (i.1+1)^k • D.part i f := by
  induction k with
  | zero => exact ⟨f,hi,he,fun _ => by rw [pow_zero,one_smul]⟩
  | succ k ih =>
    obtain ⟨g,hg,hh,ht⟩ := ih
    letI := (R.metricRoots h x hf).discrete
    letI := (R.metricRoots h x hf).full
    have ho := hh.shiftedOp (R.central h x hf) ((R.pair h x).weyl hf)
    obtain ⟨v,⟨hv',hj,he'⟩,_⟩ := (R.orbit h x).descend hf ho.smooth.continuous ho.periodic
      ho.invariant
    let u : C(X,ℝ) := ⟨v,hv'⟩
    have hu : u ∘ (R.orbit h x).chart F = _ := he'
    refine ⟨u,hj,hu.symm ▸ ho,fun i => ?_⟩
    rw [R.shifted_projection h x hf s hv a hn D i hg (g := u) hj hh hu,ht,
      smul_smul,pow_succ']

theorem smooth_extension (hi : (R.orbit h x).RotInvariant f)
    (he : SmoothFlat ((R.pair h x).roots hf) ((R.pair h x).periods hf)
      (f ∘ (R.orbit h x).chart F)) : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f := by
  haveI := hv.1
  haveI := s.openPos hv
  obtain ⟨D⟩ := Modes.decompose s hv
  apply D.rapid_smooth s
  apply D.rapid_of_powers
  intro k
  obtain ⟨g,_,_,hg⟩ := R.polar_powers h x hf s hv a hn D hi he k
  exact ⟨g,hg⟩
end Reflections

end
end PolarHeat.Riemann
