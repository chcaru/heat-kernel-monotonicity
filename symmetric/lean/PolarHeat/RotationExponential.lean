/-
The exponential of any real skew matrix is a rotation. The determinant sign follows by halving.
-/
import PolarHeat.FrobeniusRotation
import PolarHeat.ExponentialFlow

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

lemma exp_transpose (A : Mat ι) : (exp A)ᵀ = exp (Aᵀ) := by
  simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
    NormedSpace.star_exp A

lemma exp_cancel_right (A : Mat ι) : exp A * exp (-A) = 1 := by
  simpa [flow] using! MatrixFlow.reverse A 1

lemma exp_cancel_left (A : Mat ι) : exp (-A) * exp A = 1 := by
  simpa [flow] using! MatrixFlow.reverse' A 1

lemma exp_skew (u : Alg ι) : exp u.val ∈ specialOrthogonalGroup ι ℝ := by
  have h : exp u.val * (exp u.val)ᵀ = 1 := by
    rw [exp_transpose,skew_transpose,exp_cancel_right]
  refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr h,?_⟩
  have g := congrArg Matrix.det h
  rw [det_mul,det_transpose,det_one] at g
  have hh := MatrixFlow.product u.val (1/2) (1/2)
  rw [show (1/2:ℝ)+1/2=1 by norm_num,finish] at hh
  have he : 0 ≤ (exp u.val).det := by erw [hh,det_mul];exact mul_self_nonneg _
  nlinarith

def expo (u : Alg ι) : SO ι := ⟨_,exp_skew u⟩

@[simp] lemma exp_val (u : Alg ι) : (expo u).val = exp u.val := rfl

@[simp] lemma exp_zero : expo (0:Alg ι) = 1 := Subtype.ext NormedSpace.exp_zero

lemma expo_cont : Continuous (expo (ι := ι)) :=
  (MatrixFlow.smooth.continuous.comp continuous_subtype_val).subtype_mk _

end
end PolarHeat.RotationGroup
