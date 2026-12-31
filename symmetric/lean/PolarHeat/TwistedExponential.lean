/-
The horizontal exponential belongs to the orbit by the half-angle identity.
-/
import PolarHeat.TwistedMotion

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

def swap (x : r.Space) : r.Space :=
  ⟨x.val⁻¹,by
    obtain ⟨g,he⟩ := x.property
    refine ⟨r.σ g,?_⟩
    dsimp only at he ⊢
    rw [r.twice,← he,_root_.mul_inv_rev,inv_inv]⟩

lemma act_point (x y : r.Space) : (act x.val y).val = x.val * y.val * x.val := by
  change x.val * y.val * (r.σ _)⁻¹ = _
  rw [inverse,inv_inv]

def reverse (x y : r.Space) := act x.val (swap y)

lemma reverse_val (x y : r.Space) :
    (reverse x y).val = x.val * y.val⁻¹ * x.val := act_point _ _

lemma exp_neg (u : Alg ι) : expo (-u) = (expo u)⁻¹ := by
  apply Subtype.ext
  rw [inv_val,exp_val,exp_val,exp_transpose,skew_transpose]
  rfl

lemma in_orbit (r : Twist S) (h : u.val ∈ S) : expo u ∈ r.orbit := by
  refine ⟨expo ((1/2:ℝ) • u),?_⟩
  dsimp only
  rw [r.exp_map,(r.minus _).mpr (S.smul_mem _ h),exp_neg,inv_inv,expo_twice]
  norm_num

abbrev raw (x : r.Space) : Mat ι := x.val.val

lemma raw_cont : Continuous (raw (r := r)) :=
  continuous_subtype_val.comp continuous_subtype_val

def travel (r : Twist S) (u : S) : r.Space :=
  ⟨expo ⟨u.val,r.skewed u.property⟩,r.in_orbit u.property⟩

lemma travel_cont (r : Twist S) : Continuous (r.travel) :=
  Continuous.subtype_mk (RotationGroup.expo_cont.comp
    (Continuous.subtype_mk continuous_subtype_val _)) _

end Twist

end
end PolarHeat.RotationGroup
