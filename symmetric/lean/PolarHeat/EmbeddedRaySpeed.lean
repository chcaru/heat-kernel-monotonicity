/-
Read the intrinsic speed of a smooth curve in the ambient vector space.
-/
import PolarHeat.ReflectedTrajectory
import PolarHeat.IntrinsicSpeed

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ChordAtlas

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    {b : X → H} {f : X → X} {A : H →L[ℝ] H}

lemma ray_limit (h : Induced E b) {γ : ℝ → X} (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) ∞ γ)
    {v : H} (hd : HasDerivAt (b ∘ γ) v 0)
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] :
    Tendsto (fun t => dist (γ 0) (γ t)^2/t^2) (𝓝[≠] 0) (𝓝 (‖v‖^2)) := by
  have he := mfderiv_comp (0:ℝ) ((h.smooth _).mdifferentiableAt (by simp))
    ((hc _).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at he
  have ht := DFunLike.congr_fun he 1
  have hv : v = (show H from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,H) b (γ 0)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) γ 0 1)) :=
    hd.deriv.symm.trans ht
  rw [hv,h.norm]
  exact intrinsic_speed ((hc _).mdifferentiableAt (by simp))

end ChordAtlas
end
end PolarHeat.Riemann
