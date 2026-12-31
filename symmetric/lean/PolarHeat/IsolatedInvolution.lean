/-
Point symmetries are exactly isometric involutions fixing the point in isolation.
-/
import PolarHeat.CoordinateFixedGerm
import PolarHeat.InvolutionFixedGerm

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

theorem point {s : X ≃ᵢ X} {p : X} :
    AtPoint E p s ↔ s p = p ∧ Function.Involutive s ∧
      ∀ᶠ y in 𝓝 p, s y = y → y = p := by
  have ht (h : s p = p) (hi : Function.Involutive s) :
      (∀ᶠ y in 𝓝 p, s y = y → y = p) ↔
        ∀ v : TangentSpace 𝓘(ℝ,E) p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) s p v = -v := by
    have hc := Change.center E E s p
    rw [h] at hc
    rw [chart_fixed E h,negative (Change.smooth E E s p) hc (chart_square E h hi),
      Change.deriv E E s p]
    rfl
  exact ⟨fun ⟨h,hi,_,d⟩ => ⟨h,hi,(ht h hi).mpr d⟩,fun ⟨h,hi,b⟩ =>
    ⟨h,hi,isometry_smooth s,(ht h hi).mp b⟩⟩

end IsolatedSymmetry

end
end PolarHeat.Riemann
