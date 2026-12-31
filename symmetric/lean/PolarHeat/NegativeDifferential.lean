/-
Distance gradients reverse under any isometry fixing the pole with differential minus the identity.
-/
import PolarHeat.IsolatedSymmetricSpaces
import PolarHeat.DistanceDetection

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

open Change Metric
variable {p : X} {e : X ≃ᵢ X} (hp : e p = p)
    (hn : ∀ v : TangentSpace 𝓘(ℝ,E) p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p v = -v)
include hp hn

theorem reversed_gradient {y : X}
    (hy : DifferentiableAt ℝ (Join.sq (chartAt E p).symm (e y)) (chartAt E p p)) :
    fderiv ℝ (Join.sq (chartAt E p).symm y) (chartAt E p p) =
      -fderiv ℝ (Join.sq (chartAt E p).symm (e y)) (chartAt E p p) := by
  let C := chartAt E p
  let a := C p
  let f := coord E E e p
  have hc : f a = a := by
    have he := Change.center E E e p
    rw [hp] at he
    exact he
  have hl := Change.lift E E e p
  rw [hp] at hl
  have he : Join.sq C.symm y =ᶠ[𝓝 a] Join.sq C.symm (e y) ∘ f := by
    filter_upwards [hl] with u hu
    change dist (C.symm u) y ^ 2 / 2 = dist (C.symm (f u)) (e y) ^ 2 / 2
    rw [hu,e.dist_eq]
  have hd : DifferentiableAt ℝ (Join.sq C.symm (e y)) (f a) := by rwa [hc]
  rw [he.fderiv_eq,fderiv_comp _ hd ((Change.smooth E E e p).differentiableAt (by simp)),hc]
  ext v
  rw [Change.deriv E E] at hn
  exact (congrArg (fderiv ℝ (Join.sq C.symm (e y)) a) (hn v)).trans (map_neg _ _)

end IsolatedSymmetry

end
end PolarHeat.Riemann
