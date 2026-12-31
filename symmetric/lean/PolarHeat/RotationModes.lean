/-
Commuting and rotating directions satisfy the square identity on their linear spans.
-/
import PolarHeat.RotationFrequencies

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

lemma flat_mode (h : ∀ x : W, Commute (j x).val u.val) : Mode j 0 u := by
  intro x
  rw [Ring.lie_def (j x).val u.val,(h x).eq,sub_self,Bracket.zero_right,inner_zero_left,
    mul_zero,zero_pow (by decide : 2 ≠ 0),zero_smul,neg_zero]

lemma plane_modes (h : ∀ x : W, ⁅(j x).val,u.val⁆ = (2 * Real.pi * ⟪p,x⟫) • v.val)
    (g : ∀ x : W, ⁅(j x).val,v.val⁆ = - ((2 * Real.pi * ⟪p,x⟫) • u.val)) :
    Mode j p u ∧ Mode j p v := by
  constructor
  · intro x
    rw [h x,Bracket.smul_right,g x,smul_neg,smul_smul,sq]
  intro x
  rw [g x,Bracket.neg_right,Bracket.smul_right,h x,smul_smul,sq]

def modeSpace (j : W →ₗᵢ[ℝ] Alg ι) (p : W) : Submodule ℝ (Alg ι) where
  carrier := {u | Mode j p u}
  zero_mem' := by
    intro x
    simp only [Submodule.coe_zero,Bracket.zero_right,smul_zero,neg_zero]
  add_mem' := by
    intro a b ha hb x
    rw [Submodule.coe_add,Bracket.add_right,Bracket.add_right,ha x,hb x,smul_add,neg_add]
  smul_mem' := by
    intro t a ha x
    rw [coe_smul_of_tower,Bracket.smul_right,Bracket.smul_right,ha x,smul_neg,smul_comm]

end
end PolarHeat.RotationGroup
