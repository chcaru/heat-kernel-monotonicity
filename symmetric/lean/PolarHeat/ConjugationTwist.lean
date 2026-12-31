/-
A symmetric involutive matrix produces a twist on any exact negative skew eigenspace.
-/
import PolarHeat.ConjugationMatrix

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

namespace Mirror
variable (h : Mirror D)

def action (x : SO ι) : SO ι := ⟨_,h.preserve x⟩

theorem involutive : Function.Involutive h.action :=
  fun x => Subtype.ext (h.twice x.val)

def iso : SO ι ≃* SO ι where
  toFun := h.action
  invFun := h.action
  left_inv := h.involutive
  right_inv := h.involutive
  map_mul' x y := Subtype.ext (h.mult x.val y.val)

def linear : Alg ι →L[ℝ] Alg ι := LinearMap.toContinuousLinearMap {
  toFun := fun v => ⟨conjugate D v.val,show (conjugate D v.val)ᵀ = -conjugate D v.val by
    rw [h.transpose,skew_transpose]; simp [conjugate]⟩
  map_add' := fun x y => Subtype.ext (by simp [conjugate,Matrix.mul_add,Matrix.add_mul])
  map_smul' := fun c x => Subtype.ext (by simp [conjugate]) }

def realize (hs : S ≤ skew ι) (he : ∀ v : Alg ι, conjugate D v.val = -v.val ↔ v.val ∈ S) :
    Twist S where
  σ := h.iso
  twice := h.involutive
  continuous := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  θ := h.linear
  exp_map u := Subtype.ext (h.exponential u.val)
  skewed := hs
  minus v := Subtype.ext_iff.trans (he v)

end Mirror

end Twist

end
end PolarHeat.RotationGroup
