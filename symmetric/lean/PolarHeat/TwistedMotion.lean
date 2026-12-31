/-
Transitive action on the compact matrix orbit by twisted translations.
-/
import PolarHeat.RotationTwist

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

def act (g : SO ι) (x : r.Space) : r.Space :=
  ⟨g * x.val * (r.σ g)⁻¹,by
    obtain ⟨h,he⟩ := x.property
    refine ⟨g*h,?_⟩
    simp only [← he,map_mul,_root_.mul_inv_rev,mul_assoc]⟩

lemma act_mul (g h : SO ι) (x : r.Space) : act g (act h x) = act (g*h) x := by
  apply Subtype.ext
  simp [act,mul_assoc]

lemma act_one (x : r.Space) : act 1 x = x := by
  apply Subtype.ext
  simp [act]

lemma act_cont (g : SO ι) : Continuous (act (r:=r) g) := by
  haveI : IsTopologicalGroup (SO ι) := rotations_topological
  exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

def move (r : Twist S) (g : SO ι) : r.Space ≃ₜ r.Space where
  toFun := act g
  invFun := act g⁻¹
  left_inv x := by rw [act_mul,inv_mul_cancel,act_one]
  right_inv x := by rw [act_mul,mul_inv_cancel,act_one]
  continuous_toFun := act_cont g
  continuous_invFun := act_cont g⁻¹

lemma reaches (x : r.Space) : ∃ g, r.move g r.origin = x := by
  obtain ⟨g,hg⟩ := x.property
  refine ⟨g,Subtype.ext ?_⟩
  change g * 1 * _ = _
  rw [mul_one]
  exact hg

def choose (x : r.Space) := Classical.choose (reaches x)

lemma reaches_at (x : r.Space) : r.move (choose x) r.origin = x :=
  Classical.choose_spec (reaches x)

end Twist

end
end PolarHeat.RotationGroup
