/-
Decompose every subgroup tangent vector by frequency.
-/
import PolarHeat.SubrotationPlanes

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

namespace Planes
variable {f : κ → Bool → S} (d : Planes j P f)
include d

omit [Fintype κ] in
lemma perp {i k : Option κ} (e : i ≠ k) (hu : u ∈ block j f i) (hv : v ∈ block j f k) :
    ⟪u,v⟫ = 0 :=
  modes_perp d.skewed (d.spectrum i hu) (d.spectrum k hv) (d.distinct i k e)

lemma decompose (v : S) : (∑ i, (block j f i).starProjection v) = v := by
  classical
  let T := LinearMap.ker
    ((∑ i, (block j f i).starProjection.toLinearMap) - LinearMap.id)
  have h (i) (u : S) (hu : u ∈ block j f i) : u ∈ T := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,LinearMap.sum_apply]
    rw [sum_eq_single i]
    · exact starProjection_eq_self_iff.mpr hu
    · intro k _ hk
      exact (block j f k).starProjection_apply_eq_zero_iff.mpr (fun _ hz => d.perp hk hz hu)
    simp
  have ht : T = ⊤ :=
    d.full T (fun x => h none _ ⟨x,rfl⟩) (fun i t => h (some i) _ (space_mem (f i) t))
  have hv : v ∈ T := by rw [ht];trivial
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,LinearMap.sum_apply] at hv
  exact hv

end Planes

end Subrotation

end
end PolarHeat.RotationGroup
