/-
Compute the centered matrix differential on the orthogonal components.
-/
import PolarHeat.TwistedDecomposition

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

lemma pythagoras (g : Option κ → S) (hg : ∀ i, g i ∈ part j F i) :
    ‖∑ i, g i‖^2 = ∑ i, ‖g i‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum,sum_eq_single i,real_inner_self_eq_norm_sq]
  · intro k _ h
    exact d.perp h.symm (hg i) (hg k)
  simp

lemma resolve (v : S) : ‖v‖^2 = ‖j.range.starProjection v‖^2 +
    ∑ i, ‖(F i).starProjection v‖^2 := by
  have h := d.pythagoras (fun i => (part j F i).starProjection v)
    (fun i => (part j F i).starProjection_apply_mem v)
  rw [d.decompose,Fintype.sum_option] at h
  exact h

lemma middle_parts (x : W) (v : S) :
    middle (j x).val v.val =
      (∑ i, Real.sinc (Real.pi * ⟪weight Q i,x⟫) • (part j F i).starProjection v :
        S).val := by
  conv_lhs => rw [← d.decompose v]
  rw [Submodule.coe_sum,Submodule.coe_sum,map_sum]
  apply sum_congr rfl
  intro i _
  exact Subrotation.modes_value d.skewed (d.spectrum i ((part j F i).starProjection_apply_mem v)) x

end Parts

end Twist

end
end PolarHeat.RotationGroup
