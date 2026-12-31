/-
Metric differential of the subgroup exponential and its initial condition.
-/
import PolarHeat.SubrotationGeodesic

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
variable {K : Subgroup (SO ι)}

namespace Subrotation
variable {r : Realizes S K}

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ K}

namespace Model
variable (m : Model r a)
include m

lemma differential (u v : S) :
    ‖mfderiv 𝓘(ℝ,S) 𝓘(ℝ,S) (a.symm ∘ expo r) u v‖ =
      ‖fderiv ℝ NormedSpace.exp u.val v.val‖ := by
  have h := mfderiv_comp u ((m.smooth _).mdifferentiableAt (by simp))
    ((m.smooth_exp _).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  have ht := (DFunLike.congr_fun h v).symm
  simp only [Function.comp_def,read_inv,exp_val] at ht
  let L := S.subtypeL
  have he := fderiv_comp u (MatrixFlow.smooth.differentiable (by simp) (L u)) L.differentiableAt
  rw [L.fderiv] at he
  rw [← m.norm]
  exact congrArg (fun z : Mat ι => ‖z‖) (ht.trans (DFunLike.congr_fun he v))

theorem initial : ∃ A : S ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,S) ((a.symm ∘ expo r) 0),
    ∀ w, mfderiv 𝓘(ℝ,S) 𝓘(ℝ,S) (a.symm ∘ expo r) 0 w = A w := by
  apply initial_isometry
  intro v
  rw [m.differential]
  have he : HasFDerivAt NormedSpace.exp (1 : Mat ι →L[ℝ] Mat ι) (0:S).val :=
    hasFDerivAt_exp_zero
  rw [he.fderiv]
  rfl

end Model

end Subrotation

end
end PolarHeat.RotationGroup
