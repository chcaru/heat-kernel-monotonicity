/-
The transvection ray has the prescribed metric derivative. Reversal gives an exact doubling identity near the origin.
-/
import PolarHeat.TranslationRays
import PolarHeat.IntrinsicSpeed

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

theorem ray_speed :
    Tendsto (fun t : ℝ => dist x (R.Exp h x (t • v)) ^ 2 / t^2) (𝓝[≠] 0) (𝓝 (‖v‖^2)) := by
  let f := fun t : ℝ => t • v
  have hf : HasDerivAt f v 0 := by simpa [f] using (hasDerivAt_id' (0:ℝ)).smul_const v
  have hm := mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt
  have he := ((R.Exp_smooth h x) (f 0)).mdifferentiableAt (by simp)
  have hs := intrinsic_speed (he.comp (0:ℝ) hm)
  have hv : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) f 0 1 = v := by
    rw [mfderiv_eq_fderiv]
    exact hf.deriv
  rw [mfderiv_comp (0:ℝ) he hm] at hs
  have H : ‖mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) (f 0)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) f 0 1)‖ = ‖v‖ := by
    rw [hv,show f 0 = 0 from zero_smul ℝ _,R.initial h x v,R.Exp_zero h]
  change Tendsto (fun t : ℝ => dist (R.Exp h x (f 0)) (R.Exp h x (f t)) ^ 2 / t^2)
    (𝓝[≠] 0) (𝓝 (‖mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) (f 0)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) f 0 1)‖^2)) at hs
  rw [H,show f 0 = 0 from zero_smul ℝ _,R.Exp_zero h] at hs
  exact hs

theorem doubling (hd : dist x (R.Exp h x v) < R.r) :
    dist x (R.Exp h x ((2:ℝ) • v)) = 2 * dist x (R.Exp h x v) := by
  have he := R.reversal h x v 1 0
  rw [one_smul,zero_smul,R.Exp_zero h,mul_one,sub_zero] at he
  rw [← he,dist_comm x (R.Exp h x v)]
  exact R.metric.opposite (R.Exp h x v) x (by rw [dist_comm]; exact hd)

end Reflections

end
end PolarHeat.Riemann
