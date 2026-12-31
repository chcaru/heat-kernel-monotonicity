/-
Uniqueness at time one of the geodesic with any prescribed initial vector.
-/
import PolarHeat.ExponentialEndpoint
import PolarHeat.UniqueVelocity
import PolarHeat.AffineMetricSpeed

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

theorem endpoint_unique {y : X} (hy : Endpoint E x v y) : y = R.Exp h x v := by
  obtain ⟨γ,hγ,hx,hv,rfl⟩ := hy
  subst x
  obtain ⟨d,hg⟩ := Affine.geodesic_iff.mp hγ
  have ha := Affine.velocity (E:=E) hg 0
  rw [hv] at ha
  apply R.same_velocity h _ v (ha.symm ▸ hg) rfl
  have hs := Affine.smooth (E:=E) hg
  have hd : DifferentiableAt ℝ (b ∘ γ) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp (((h.smooth.comp hs) 0).mdifferentiableAt (by simp))
  have hi := mfderiv_comp 0 ((h.smooth _).mdifferentiableAt (by simp))
    ((hs 0).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hi
  have he : deriv (b ∘ γ) 0 = D (E:=E) (b:=b) (γ 0) v := by
    rw [← fderiv_apply_one_eq_deriv,hi,← hv]
    rfl
  rw [← he]
  exact hd.hasDerivAt

end Reflections
end
end PolarHeat.Riemann
