/-
The zero subspace and all the nonzero rotation planes give an orthogonal resolution.
-/
import PolarHeat.RotationPlanes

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

omit [Fintype κ] in
lemma perp {i k : Option κ} (e : i ≠ k) (hu : u ∈ block j f i) (hv : v ∈ block j f k) :
    ⟪u,v⟫ = 0 :=
  Mode.perp (d.spectrum i hu) (d.spectrum k hv) (d.distinct i k e)

lemma decompose (v : Alg ι) : (∑ i, (block j f i).starProjection v) = v := by
  classical
  let S := LinearMap.ker
    ((∑ i, (block j f i).starProjection.toLinearMap) - LinearMap.id)
  have h (i) (u : Alg ι) (hu : u ∈ block j f i) : u ∈ S := by
    rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,LinearMap.sum_apply]
    rw [sum_eq_single i]
    · exact starProjection_eq_self_iff.mpr hu
    · intro k _ hk
      exact (block j f k).starProjection_apply_eq_zero_iff.mpr (fun _ hz => d.perp hk hz hu)
    simp
  have ht : S = ⊤ :=
    d.full S (fun x => h none _ ⟨x,rfl⟩) (fun i t => h (some i) _ (space_mem (f i) t))
  have hv : v ∈ S := by rw [ht];trivial
  rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,LinearMap.sum_apply] at hv
  exact hv

end Planes

end
end PolarHeat.RotationGroup
