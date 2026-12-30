/-
Every twice differentiable polar eigenfunction extends uniquely to a smooth invariant manifold eigenfunction, across all orbits.
-/
import PolarHeat.AmbientEigen
import PolarHeat.SpectrumAtPole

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

theorem extend_eigen (s : Symmetric E X) {p : F → ℝ}
    (hp : RadialEigen ((R.pair h x).roots hf) ((R.pair h x).periods hf) r p) :
    ∃! u : X → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u ∧
      (R.orbit h x).RotInvariant u ∧ (∀ y, -laplacian E u y = r * u y) ∧
      u ∘ (R.orbit h x).chart F = p := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  letI := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  letI := (R.metricRoots h x hf).discrete
  letI := (R.metricRoots h x hf).full
  obtain ⟨μ,K,k⟩ := s.kernel.1
  obtain ⟨ν,_,B,a⟩ := exists_average ((R.pair h x).periods hf)
  obtain ⟨n,hn⟩ := (R.metricRoots h x hf).dimensions
  obtain ⟨u,⟨hu,hi,he⟩,_⟩ := (R.orbit h x).descend hf hp.smooth.continuous hp.periodic hp.invariant
  have hm := R.ambient_eigen h x hf s k.volume a hn (f := ⟨u,hu⟩) hi
    (show RadialEigen _ _ r _ from he.symm ▸ hp)
  exact ⟨u,⟨Modes.smooth hm.1,hi,hm.2,he⟩,fun v hv => hv.2.1.ext hf hi (hv.2.2.2.trans he.symm)⟩
end Reflections

end
end PolarHeat.Riemann
