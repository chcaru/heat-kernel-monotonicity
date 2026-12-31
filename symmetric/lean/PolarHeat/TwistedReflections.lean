/-
Horizontal one-parameter curves reflect about every point and have translation invariant distances.
-/
import PolarHeat.TwistedSymmetric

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

lemma travel_reverse (r : Twist S) (v : S) (s t : ℝ) :
    reverse (r.travel (s • v)) (r.travel (t • v)) = r.travel ((2*s-t) • v) := by
  apply Subtype.ext
  rw [reverse_val]
  let u : Alg ι := ⟨v.val,r.skewed v.property⟩
  change expo (s • u) * (expo (t • u))⁻¹ * expo (s • u) = expo ((2*s-t) • u)
  rw [← exp_neg,show -(t • u) = (-t) • u from (_root_.neg_smul t u).symm]
  apply Subtype.ext
  change flow v.val s * flow v.val (-t) * flow v.val s = flow v.val (2*s-t)
  rw [← MatrixFlow.product,← MatrixFlow.product,show s + -t+s = 2*s-t by ring]

open Riemann ChordAtlas

variable {X : Type} [MetricSpace X] [ChartedSpace S X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,S) x)]
    {a : X ≃ r.Space}

namespace Model
variable (m : Model r a)
include m

lemma reflects (v : S) (s : ℝ) : ∃ e : X ≃ᵢ X, AtPoint S (a.symm (r.travel (s • v))) e ∧
    ∀ t : ℝ, e (a.symm (r.travel (t • v))) = a.symm (r.travel ((2*s-t) • v)) := by
  obtain ⟨e,hx,hy⟩ := m.at_point (a.symm (r.travel (s • v)))
  refine ⟨e,hx,fun t => a.injective ?_⟩
  simp only [hy,a.apply_symm_apply,travel_reverse]

lemma along (v : S) (s t : ℝ) :
    dist (a.symm (r.travel (s • v))) (a.symm (r.travel (t • v))) =
      dist (a.symm (r.travel ((0:ℝ) • v))) (a.symm (r.travel ((t-s) • v))) := by
  obtain ⟨e,_,he⟩ := m.reflects v (t/2)
  rw [← e.dist_eq (a.symm _) (a.symm (r.travel (t • v))),he,he,mul_div_cancel₀ _ two_ne_zero,
    sub_self,dist_comm]

end Model

end Twist

end
end PolarHeat.RotationGroup
