/-
The ambient map A ↦ x Aᵀ x reverses the entire intrinsic tangent at x.
-/
import PolarHeat.RotationTangent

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

lemma tangent_form (x : X) (v : TangentSpace 𝓘(ℝ,Alg ι) x) :
    ∃ u : Alg ι, (show Mat ι from mfderiv 𝓘(ℝ,Alg ι) 𝓘(ℝ,Mat ι) (read a) x v) =
      read a x * u.val := by
  obtain ⟨A,hA⟩ := m.atBase_initial x
  obtain ⟨u,hu⟩ := A.surjective v
  have hg := m.d_atBase x u
  rw [hA,hu,atBase_zero] at hg
  exact ⟨_,hg⟩

lemma tangent_neg (x : X) (v : TangentSpace 𝓘(ℝ,Alg ι) x) :
    reversal (a x) (mfderiv 𝓘(ℝ,Alg ι) 𝓘(ℝ,Mat ι) (read a) x v) =
      -(show Mat ι from mfderiv 𝓘(ℝ,Alg ι) 𝓘(ℝ,Mat ι) (read a) x v) := by
  obtain ⟨u,h⟩ := m.tangent_form x v
  let w : Mat ι := mfderiv 𝓘(ℝ,Alg ι) 𝓘(ℝ,Mat ι) (read a) x v
  change w = _ at h
  change reversal (a x) w = -w
  rw [reversal_eq,h,read,transpose_mul,skew_transpose,Matrix.mul_assoc,
    Matrix.mul_assoc,left_inverse,Matrix.mul_one,Matrix.mul_neg]

end Model

end
end PolarHeat.RotationGroup
