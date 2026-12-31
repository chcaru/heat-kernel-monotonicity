/-
The Gaussian reading is globally smooth in space as a continuous-function-valued map.
-/
import PolarHeat.ReadingFamily

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

variable {l : StrongDual ℝ C(X,ℝ)} {A : ℝ → StrongDual ℝ C(X,ℝ)}
    (ev : Evolution (generator E X) l A) {t : ℝ}

open Geometry

variable {I : Type} [TopologicalSpace I] [CompactSpace I] [Nonempty I] {τ : C(I,ℝ)}
include ev

theorem Evolution.family (hl : Positive l) (hτ : ∀ i, 0 < τ i) :
    ∃ W : X → C(I,ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,C(I,ℝ)) ∞ W ∧
      ∀ y i, W y i = reading E (A (τ i)) y := by
  have h (x : X) : Continuous (fun i => reading E (A (τ i)) x) := by
    obtain ⟨W,_,e⟩ := ev.local_family hl hτ 0 x
    exact (W x).continuous.congr e.self_of_nhds
  let W : X → C(I,ℝ) := fun x => ⟨_,h x⟩
  refine ⟨W,?_,fun _ _ => rfl⟩
  apply contMDiff_infty.mpr
  intro m x
  obtain ⟨U,hU,e⟩ := ev.local_family hl hτ m x
  apply hU.congr_of_eventuallyEq
  filter_upwards [e] with y hy
  exact ContinuousMap.ext fun i => (hy i).symm

theorem Evolution.smooth (hl : Positive l) (ht : 0 < t) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (reading E (A t)) := by
  obtain ⟨W,hW,e⟩ := ev.family hl (τ:=ContinuousMap.const Unit t) (fun _ => ht)
  exact ((ContinuousMap.evalCLM ℝ (M:=ℝ) ()).contMDiff.comp hW).congr
    (fun y => (e y ()).symm)

end
end PolarHeat.Riemann.Diffusion
