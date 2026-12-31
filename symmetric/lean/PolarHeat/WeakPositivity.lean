/-
The constant test proves conservation and positivity of weak heat evolution.
-/
import PolarHeat.TestIncrements
import PolarHeat.PositiveLaws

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

include ev

theorem Evolution.conserve (ht : 0 < t) : A t 1 = l 1 := by
  let u : domain E X := ⟨1,twice_of_smooth contMDiff_const⟩
  have he : generator E X u = 0 := ContinuousMap.ext (laplacian_const (E:=E) 1)
  have h : ‖A t 1 - l 1‖ ≤ _ := ev.increment ht u
  rw [he,norm_zero,mul_zero,zero_mul,norm_le_zero_iff,sub_eq_zero] at h
  exact h

theorem Evolution.positive (hl : Positive l) (ht : 0 < t) : Positive (A t) :=
  (ev.bound t).trans (le_trans hl (ev.conserve ht).ge)

end
end PolarHeat.Riemann.Diffusion
