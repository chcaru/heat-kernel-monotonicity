/-
Build the intrinsic Jacobi frame and compute the full quadratic form.
-/
import PolarHeat.TwistedPythagoras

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
namespace Twist
variable {r : Twist S}

open PDE Module Submodule
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {j : W →ₗᵢ[ℝ] S} {κ : Type} {Q : κ → Factor W} {F : κ → Submodule ℝ S} {u v : S}

namespace Parts
variable [Fintype κ] (d : Parts j Q F)
include d

def jacobi (d : Parts j Q F) : JacobiFrame Q where
  E := S
  axis := j
  root i := F i
  rank := d.ranks
  resolve := d.resolve

lemma formula (x : W) (v : S) :
    ‖fderiv ℝ NormedSpace.exp (j x).val v.val‖^2 = d.jacobi.form x v := by
  let g := fun i => Real.sinc (Real.pi * ⟪weight Q i,x⟫) • (part j F i).starProjection v
  rw [← middle_norm ⟨_,d.skewed (j x).property⟩ v.val,d.middle_parts]
  change ‖∑ i, g i‖^2 = _
  rw [d.pythagoras g (fun i => (part j F i).smul_mem _
    ((part j F i).starProjection_apply_mem v)),Fintype.sum_option]
  simp only [g,weight,part,inner_zero_left,mul_zero,Real.sinc_zero,one_smul,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rfl

end Parts

end Twist

end
end PolarHeat.RotationGroup
