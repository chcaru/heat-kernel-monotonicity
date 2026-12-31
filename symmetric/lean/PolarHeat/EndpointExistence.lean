/-
Every tangent vector gives an actual solution of the initial value problem, including the zero vector.
-/
import PolarHeat.EndpointUniqueness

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

theorem endpoint {y : X} : Endpoint E x v y ↔ y = R.Exp h x v := by
  refine ⟨R.endpoint_unique h x v,?_⟩
  rintro rfl
  let f : ℝ → TangentSpace 𝓘(ℝ,E) x := fun t => t • v
  have hz : f 0 = 0 := zero_smul _ _
  refine ⟨R.Exp h x ∘ f,Affine.geodesic_iff.mpr ⟨_,R.geodesic h x v⟩,?_,?_,?_⟩
  · rw [Function.comp_apply,hz,R.Exp_zero]
  · have ht : HasDerivAt f v 0 := by
      simpa only [one_smul] using! (hasDerivAt_id' (0:ℝ)).smul_const v
    have hd := mfderiv_comp 0 ((R.Exp_smooth h x (f 0)).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.mpr ht.differentiableAt)
    rw [mfderiv_eq_fderiv] at hd
    refine (DFunLike.congr_fun hd 1).trans ?_
    change mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) x) 𝓘(ℝ,E) (R.Exp h x) (f 0)
      (fderiv ℝ f 0 1) = v
    rw [fderiv_apply_one_eq_deriv,ht.deriv,hz,R.initial]
  · simp [f]

end Reflections
end
end PolarHeat.Riemann
