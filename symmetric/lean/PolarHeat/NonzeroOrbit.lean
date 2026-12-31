/-
A nonzero initial velocity of a smooth group orbit forces infinitely many distinct images.
-/
import PolarHeat.RootOrbitSpeed

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Real

omit [FiniteDimensional ℝ E] in
theorem IsometricFlow.infinite {g : ℝ → X ≃ᵢ X} (h : IsometricFlow E g)
    (y : X) (hy : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => g t y) 0 1 ≠ 0) :
    (Set.range (fun t => g t y)).Infinite := by
  intro hf
  let S := Set.range (fun t => g t y)
  haveI : Finite S := hf.fintype.finite
  haveI : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_range (h.curve y).continuous)
  have hu : S.Subsingleton := by
    rw [← Set.subsingleton_coe]
    exact ⟨fun x y => isPreconnected_univ.subsingleton (Set.mem_univ x) (Set.mem_univ y)⟩
  have he : (fun t => g t y) = fun _ => g 0 y :=
    funext fun t => hu (Set.mem_range_self t) (Set.mem_range_self 0)
  apply hy
  rw [he,mfderiv_const]
  rfl
end
end PolarHeat.Riemann
