/-
An arbitrary restricted presentation has the same exponential and the same directional length data.
-/
import PolarHeat.UniqueVelocity
import PolarHeat.ManifoldList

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

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ)
    (e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (q.expo 0))
    (he : ∀ w : q.J.E, mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) q.expo 0 w = e w)
include he

omit [FiniteDimensional ℝ V] in
theorem agree (w : q.J.E) : q.expo w = R.Exp h (q.expo 0) (e w) := by
  have hi := mfderiv_comp 0 ((h.smooth (q.expo 0)).mdifferentiableAt (by simp))
    ((q.smooth 0).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hi
  have hd : DifferentiableAt ℝ (b ∘ q.expo) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp
      (((h.smooth.comp q.smooth) 0).mdifferentiableAt (by simp))
  have hv : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const w
  have ha := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hv (by simp)
  have hb : fderiv ℝ (b ∘ q.expo) 0 w = D (E := E) (b := b) (q.expo 0) (e w) := by
    rw [hi,← he]
    rfl
  rw [hb] at ha
  have hg : Geodesic ‖e w‖ (fun t : ℝ => q.expo (t • w)) := by
    rw [e.norm_map]
    exact q.rays w
  simpa using R.same_velocity h _ (e w) hg (by simp) ha

omit [FiniteDimensional ℝ V] in
theorem transported_form (v : V) (z : q.J.E) :
    ‖mfderiv 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) (q.expo 0)) 𝓘(ℝ,E) (R.Exp h (q.expo 0))
        (e (q.J.axis v)) (e z)‖ ^ 2 = q.J.form v z := by
  have hs : ContMDiff 𝓘(ℝ,q.J.E) 𝓘(ℝ,TangentSpace 𝓘(ℝ,E) (q.expo 0)) ∞ e :=
    contMDiff_iff_contDiff.mpr e.contDiff
  have hh := mfderiv_comp (q.J.axis v)
    (((R.Exp_smooth h (q.expo 0)) _).mdifferentiableAt (by simp))
    ((hs _).mdifferentiableAt (by simp))
  have he' : R.Exp h (q.expo 0) ∘ e = q.expo := funext fun w => (R.agree h q e he w).symm
  rw [mfderiv_eq_fderiv,e.fderiv] at hh
  have hz : ‖mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) (R.Exp h (q.expo 0) ∘ e) (q.J.axis v) z‖^2 = q.J.form v z := by
    rw [he']
    exact q.jacobi v z
  rw [hh] at hz
  exact hz
end Reflections

end
end PolarHeat.Riemann
