/-
Mutual orthogonality from distinct frequencies and the resolution of the identity.
-/
import PolarHeat.TwistedModes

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

omit [Fintype κ] in
lemma perp {i k : Option κ} (e : i ≠ k) (hu : u ∈ part j F i) (hv : v ∈ part j F k) :
    ⟪u,v⟫ = 0 :=
  Subrotation.modes_perp d.skewed (d.spectrum i hu) (d.spectrum k hv) (d.distinct i k e)

lemma decompose (v : S) : (∑ i, (part j F i).starProjection v) = v := by
  classical
  let T := LinearMap.ker
    ((∑ i, (part j F i).starProjection.toLinearMap) - LinearMap.id)
  have h (i) (u : S) (hu : u ∈ part j F i) : u ∈ T := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,LinearMap.sum_apply]
    rw [sum_eq_single i]
    · exact starProjection_eq_self_iff.mpr hu
    · intro k _ hk
      exact (part j F k).starProjection_apply_eq_zero_iff.mpr (fun _ hz => d.perp hk hz hu)
    simp
  have ht : T = ⊤ :=
    d.full T (fun x => h none _ ⟨x,rfl⟩) (fun i _ hy => h (some i) _ hy)
  have hv : v ∈ T := by rw [ht];trivial
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,LinearMap.sum_apply] at hv
  exact hv

end Parts

end Twist

end
end PolarHeat.RotationGroup
