/-
The matrix differential gives the actual norm of the differential of the Riemannian exponential.
-/
import PolarHeat.RotationGeodesic

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace (Alg ι) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg ι) x)]
    {a : X ≃ SO ι}

namespace Model
variable (m : Model a)
include m

lemma differential (u v : Alg ι) :
    ‖mfderiv 𝓘(ℝ,Alg ι) 𝓘(ℝ,Alg ι) (a.symm ∘ expo) u v‖ =
      ‖fderiv ℝ NormedSpace.exp u.val v.val‖ := by
  have h := mfderiv_comp u ((m.smooth _).mdifferentiableAt (by simp))
    ((m.smooth_exp _).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  have ht := (DFunLike.congr_fun h v).symm
  simp only [Function.comp_def,read_inv,exp_val] at ht
  let L := (skew ι).subtypeL
  have he := fderiv_comp u (MatrixFlow.smooth.differentiable (by simp) (L u)) L.differentiableAt
  rw [L.fderiv] at he
  rw [← m.norm]
  exact congrArg (fun z : Mat ι => ‖z‖) (ht.trans (DFunLike.congr_fun he v))

theorem initial : ∃ A : Alg ι ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,Alg ι) ((a.symm ∘ expo) 0),
    ∀ w, mfderiv 𝓘(ℝ,Alg ι) 𝓘(ℝ,Alg ι) (a.symm ∘ expo) 0 w = A w := by
  apply initial_isometry
  intro v
  rw [m.differential]
  have he : HasFDerivAt NormedSpace.exp (1 : Mat ι →L[ℝ] Mat ι) (0:Alg ι).val :=
    hasFDerivAt_exp_zero
  rw [he.fderiv]
  rfl

end Model

end
end PolarHeat.RotationGroup
