/-
The full Duhamel expression depends smoothly on the pole, including at zero final smoothing time.
-/
import PolarHeat.TrialObservation
import PolarHeat.SlabTransfer
import PolarHeat.AdjointTrial

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]

open Diffusion
include b

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    {I : Type} [TopologicalSpace I] [CompactSpace I] {c τ : C(I,ℝ)} {T : ℝ}
    (ev : Evolution (generator E X) l A)

omit b in
def observe (G : E → E → Form E) (F : E → E → X) (r : ℝ) (χ : E → ℝ) (n : ℕ)
    (l : StrongDual ℝ C(X,ℝ)) (A : ℝ → StrongDual ℝ C(X,ℝ))
    (a : E) (t τ : ℝ) :=
  l (profile G F r χ n a τ) -
    ∫ s in (0:ℝ)..t, A s (defect G F r χ n a (τ-s))

include ev
theorem observation (hn : 2 * (m:ℝ) < -halfDim E + n)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, c i ≤ τ i) (hτ : ∀ i, 0 < τ i) (hT : 0 ≤ T)
    (hu : ∀ i, τ i ≤ T) :
    ∃ W : E → C(I,ℝ), ContDiffOn ℝ m W S ∧
      ∀ a ∈ S, ∀ i, W a i = observe G F r χ n l A a (c i) (τ i) := by
  have h₀ : 0 < -halfDim E + n := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have h₁ := Vary.smooth b.domain (fun _ ha i => b.observed (l:=l) hτ ha n m i)
  have h₂ := Vary.smooth b.domain (fun _ ha i => b.slab_regular (t:=T) hn ha i)
  have h₃ := (ev.traceMap hT c τ).contDiff.comp_contDiffOn h₂
  refine ⟨_,h₁.sub h₃,fun a ha i => ?_⟩
  rw [ContinuousMap.sub_apply,Vary.pack_eq (fun j => b.observed (l:=l) hτ ha n m j),
    Function.comp_apply,ev.transfer hT c τ _ _ (b.slab_defect h₀ ha) i (hc i) (hd i) (hu i)]
  rfl

end Patch
end Moving
end
end PolarHeat.Riemann
