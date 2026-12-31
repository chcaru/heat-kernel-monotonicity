/-
Pythagoras for all components and all centered differentials.
-/
import PolarHeat.RotationDecomposition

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

lemma pythagoras (g : Option κ → Alg ι) (hg : ∀ i, g i ∈ block j f i) :
    ‖∑ i, g i‖^2 = ∑ i, ‖g i‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum,sum_eq_single i,real_inner_self_eq_norm_sq]
  · intro k _ h
    exact d.perp h.symm (hg i) (hg k)
  simp

lemma resolve (v : Alg ι) : ‖v‖^2 = ‖j.range.starProjection v‖^2 +
    ∑ i, ‖(space (f i)).starProjection v‖^2 := by
  have h := d.pythagoras (fun i => (block j f i).starProjection v)
    (fun i => (block j f i).starProjection_apply_mem v)
  rw [d.decompose,Fintype.sum_option] at h
  exact h

set_option maxHeartbeats 600000 in
lemma middle_parts (x : W) (v : Alg ι) :
    middle (j x).val v.val =
      (∑ i, Real.sinc (Real.pi * ⟪weight P i,x⟫) • (block j f i).starProjection v :
        Alg ι).val := by
  conv_lhs => rw [← d.decompose v]
  rw [Submodule.coe_sum,Submodule.coe_sum,map_sum]
  apply sum_congr rfl
  intro i _
  exact Mode.value (d.spectrum i ((block j f i).starProjection_apply_mem v)) x

end Planes

end
end PolarHeat.RotationGroup
