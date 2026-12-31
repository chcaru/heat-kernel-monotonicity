/-
Recover orthogonality of distinct rotational frequencies, including the zero mode of the Cartan subspace.
-/
import PolarHeat.RotationSkewAction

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

def Mode (j : W →ₗᵢ[ℝ] Alg ι) (p : W) (u : Alg ι) : Prop :=
  ∀ x : W, ⁅(j x).val,⁅(j x).val,u.val⁆⁆ = -((2 * Real.pi * ⟪p,x⟫)^2 • u.val)

lemma Mode.perp (h : Mode j p u) (g : Mode j q v)
    (hn : ¬ (p = q ∨ p = -q)) : ⟪u,v⟫ = 0 := by
  change ⟪u.val,v.val⟫ = 0
  by_contra he
  apply hn
  apply JacobiFrame.shape
  intro x
  have ht := action_square (j x) u.val v.val
  rw [h x,g x,inner_neg_left,inner_neg_right,real_inner_smul_left,real_inner_smul_right,
    neg_inj,mul_left_inj' he,mul_pow,mul_pow _ ⟪q,x⟫] at ht
  have ha : 0 < (2 * Real.pi)^2 := by positivity
  exact sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mp
    (by rw [sq_abs,sq_abs];exact mul_left_cancel₀ ha.ne' ht)

lemma Mode.value (h : Mode j p u) (x : W) :
    middle (j x).val u.val = Real.sinc (Real.pi * ⟪p,x⟫) • u.val := by
  rcases middle_square (h x) with e | e
  · rwa [show 2*Real.pi*⟪p,x⟫/2 = Real.pi*⟪p,x⟫ by ring] at e
  have ht := action_skew (j x) ⁅(j x).val,u.val⁆ u.val
  rw [h x,e,zero_pow (by decide : 2 ≠ 0),zero_smul,neg_zero,inner_zero_left] at ht
  have hc := inner_self_eq_zero.mp (neg_eq_zero.mp ht.symm)
  rw [Ring.lie_def,sub_eq_zero,← commute_iff_eq] at hc
  rw [middle_comm hc,show Real.pi * ⟪p,x⟫ = 0 by linarith,Real.sinc_zero,one_smul]

end
end PolarHeat.RotationGroup
