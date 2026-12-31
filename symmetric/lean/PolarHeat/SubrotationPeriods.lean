/-
The exponential kernel on the abelian subspace is an integral submodule.
-/
import PolarHeat.SubrotationRestricted

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
variable {K : Subgroup (SO ι)}

namespace Subrotation
variable {r : Realizes S K} {u v : S}

open PDE Module Submodule
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {j : W →ₗᵢ[ℝ] S} {p q : W} {κ : Type} [Fintype κ] {P : κ → Factor W}

def periods (j : W →ₗᵢ[ℝ] S) (h : ∀ x y, Commute (j x).val (j y).val) : Submodule ℤ W :=
  AddSubgroup.toIntSubmodule {
    carrier := {x | exp (j x).val = 1}
    zero_mem' := by
      change exp (j 0).val = 1
      rw [map_zero]
      exact NormedSpace.exp_zero
    add_mem' := by
      letI := NormedAlgebra.restrictScalars ℚ ℝ (Mat ι)
      intro x y hx hy
      change exp (j (x+y)).val = 1
      rw [map_add,Submodule.coe_add,NormedSpace.exp_add_of_commute (h x y),hx,hy,one_mul]
    neg_mem' := by
      intro x hx
      change exp (j (-x)).val = 1
      have e := exp_cancel_left (j x).val
      erw [hx,Matrix.mul_one] at e
      rw [map_neg,Submodule.coe_neg]
      exact e }

lemma periods_iff (h : ∀ x y, Commute (j x).val (j y).val) (x : W) :
    exp (j x).val = 1 ↔ x ∈ periods j h := Iff.rfl

end Subrotation

end
end PolarHeat.RotationGroup
