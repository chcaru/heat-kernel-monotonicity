/-
The ambient logarithm is smooth near the identity and skew on rotations. The inverse identities use the full matrix exponential.
-/
import PolarHeat.RotationNorms
import PolarHeat.SmoothInverse

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open Geometry

lemma log_exists (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∃ g : Mat ι → Mat ι, LocalInverse NormedSpace.exp g 0 := by
  refine inverse_exists (A := ContinuousLinearEquiv.refl ℝ (Mat ι))
    (.of_forall fun _ => MatrixFlow.smooth.contDiffAt) ?_
  exact hasFDerivAt_exp_zero

variable {g : Mat ι → Mat ι} (l : LocalInverse NormedSpace.exp g 0)
include l

lemma log_one : g 1 = 0 := by simpa using! l.left.self_of_nhds

lemma log_near : ∀ᶠ A in 𝓝 (1:Mat ι), ContDiffAt ℝ ∞ g A ∧ exp (g A) = A := by
  simpa using! l.regular.and l.right

lemma log_skew : ∀ᶠ x in 𝓝 (1:SO ι), g x.val ∈ skew ι := by
  have h : Tendsto (fun x : SO ι => g x.val) (𝓝 1) (𝓝 0) := by
    have he : Tendsto (fun x : SO ι => x.val) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto _
    simpa only [log_one l,Function.comp_def] using! ((log_near l).self_of_nhds.1.continuousAt.tendsto.comp he)
  have h₁ : Tendsto (fun x : SO ι => (g x.val)ᵀ) (𝓝 1) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_id (X := Mat ι)).matrix_transpose.tendsto 0).comp h
  have h₂ : Tendsto (fun x : SO ι => -g x.val) (𝓝 1) (𝓝 0) := by simpa using! h.neg
  filter_upwards [h₁.eventually l.left,h₂.eventually l.left,
    (continuous_subtype_val.tendsto (1:SO ι)).eventually (log_near l)] with x ha hb he
  change (g x.val)ᵀ = -g x.val
  have hg : exp (-g x.val) = x.valᵀ := by
    have hi := exp_cancel_left (g x.val)
    rw [he.2] at hi
    rw [← Matrix.mul_one (exp _),← right_inverse x,← Matrix.mul_assoc,hi,Matrix.one_mul]
  rw [← exp_transpose,he.2] at ha
  rw [hg] at hb
  exact ha.symm.trans hb

end
end PolarHeat.RotationGroup
