/-
Explicit Jacobi metric formula on the whole flat, with the zero frequency separated.
-/
import PolarHeat.RotationPythagoras

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE Module Submodule
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {j : W →ₗᵢ[ℝ] Alg ι} {p q : W} {κ : Type} [Fintype κ] {P : κ → Factor W}

namespace Planes
variable {f : κ → Bool → Alg ι} (d : Planes j P f)
include d

def jacobi (d : Planes j P f) : JacobiFrame P where
  E := Alg ι
  axis := j
  root i := space (f i)
  rank := d.ranks
  resolve := d.resolve

set_option maxHeartbeats 600000 in
lemma formula (x : W) (v : Alg ι) :
    ‖fderiv ℝ NormedSpace.exp (j x).val v.val‖^2 = d.jacobi.form x v := by
  let g := fun i => Real.sinc (Real.pi * ⟪weight P i,x⟫) • (block j f i).starProjection v
  rw [← middle_norm (j x) v.val,d.middle_parts]
  change ‖∑ i, g i‖^2 = _
  rw [d.pythagoras g (fun i => (block j f i).smul_mem _
    ((block j f i).starProjection_apply_mem v)),Fintype.sum_option]
  simp only [g,weight,block,inner_zero_left,mul_zero,Real.sinc_zero,one_smul,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rfl

end Planes

end
end PolarHeat.RotationGroup
