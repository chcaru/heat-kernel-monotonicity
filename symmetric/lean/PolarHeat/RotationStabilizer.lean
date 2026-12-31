/-
The closed-subgroup conditions defining the constrained matrix normalizer.
-/
import PolarHeat.RotationAdjoint

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

lemma commute_inv {C : Mat ι} {x : SO ι} (h : Commute C x.val) : Commute C (x⁻¹).val := by
  rw [inv_val]
  change _ * _ = _ * _
  calc
    _ = x.valᵀ * (x.val * C) * x.valᵀ := by rw [← Matrix.mul_assoc,left_inverse,Matrix.one_mul]
    _ = _ := by rw [← h.eq,Matrix.mul_assoc,Matrix.mul_assoc,right_inverse,Matrix.mul_one]

lemma Preserves.inverse (h : Preserves S x) : Preserves S x⁻¹ := by
  intro A
  have e := h (conjAct x⁻¹ A)
  rw [← conjAct_mul,mul_inv_cancel,conjAct_one] at e
  rw [e,← conjAct_mul,inv_mul_cancel,conjAct_one]

def stabilizer (S : Submodule ℝ (Mat ι)) (C D : Mat ι) : Subgroup (SO ι) where
  carrier := {x | Commute C x.val ∧ Commute D x.val ∧ Preserves S x}
  one_mem' := ⟨Commute.one_right _,Commute.one_right _,by intro A;simp⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨hx.1.mul_right hy.1,hx.2.1.mul_right hy.2.1,?_⟩
    intro A
    rw [conjAct_mul,hx.2.2,hy.2.2,conjAct_mul]
  inv_mem' := by
    intro x hx
    exact ⟨commute_inv hx.1,commute_inv hx.2.1,hx.2.2.inverse⟩

end
end PolarHeat.RotationGroup
