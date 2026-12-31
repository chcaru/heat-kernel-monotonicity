/-
Point symmetry acts by negation on the entire tangent space.
-/
import PolarHeat.TwistedTangent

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
namespace Twist
variable {r : Twist S}

lemma matrix_flip (g h : SO ι) (A : Mat ι) :
    (g.val * h.val) * (g.val * A * h.val)ᵀ * (g.val * h.val) = g.val * Aᵀ * h.val := by
  rw [transpose_mul,transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ h.val,← Matrix.mul_assoc h.val,right_inverse,
    Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ g.val,
    left_inverse,Matrix.mul_one]

lemma flip_horizontal (x : r.Space) (v : S) :
    reversal x.val (r.slide (choose x) v.val) = -r.slide (choose x) v.val := by
  have he : x.val.val = (choose x).val * ((r.σ (choose x))⁻¹).val := by
    have hu : r.slide (choose x) 1 = x.val.val := congrArg raw (reaches_at x)
    rwa [slide,Matrix.mul_one,eq_comm] at hu
  rw [reversal_eq,he,slide,matrix_flip,show v.valᵀ = -v.val from r.skewed v.property,
    Matrix.mul_neg,Matrix.neg_mul]

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ r.Space}

namespace Model
variable (m : Model r a)
include m

lemma tangent_form (x : X) (v : TangentSpace 𝓘(ℝ,S) x) :
    ∃ u : S, (show Mat ι from mfderiv 𝓘(ℝ,S) 𝓘(ℝ,Mat ι) (read a) x v) =
      r.slide (choose (a x)) u.val := by
  obtain ⟨A,hA⟩ := m.atBase_initial x
  obtain ⟨u,hu⟩ := A.surjective v
  have hg := m.d_atBase x u
  rw [hA,hu,atBase_zero] at hg
  exact ⟨_,hg⟩

lemma tangent_neg (x : X) (v : TangentSpace 𝓘(ℝ,S) x) :
    reversal (a x).val (mfderiv 𝓘(ℝ,S) 𝓘(ℝ,Mat ι) (read a) x v) =
      -(show Mat ι from mfderiv 𝓘(ℝ,S) 𝓘(ℝ,Mat ι) (read a) x v) := by
  obtain ⟨u,h⟩ := m.tangent_form x v
  let w : Mat ι := mfderiv 𝓘(ℝ,S) 𝓘(ℝ,Mat ι) (read a) x v
  change w = _ at h
  change reversal (a x).val w = -w
  rw [h,flip_horizontal]

end Model

end Twist

end
end PolarHeat.RotationGroup
