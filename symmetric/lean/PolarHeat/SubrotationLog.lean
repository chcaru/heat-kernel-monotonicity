/-
The ordinary matrix logarithm restricts to a local chart.
-/
import PolarHeat.SubrotationExp
import PolarHeat.RotationLogarithm

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

attribute [local instance] rotations_topological
variable {K : Subgroup (SO ι)}

namespace Subrotation
variable {r : Realizes S K}

structure PatchData (r : Realizes S K) where
  L : Mat ι → S
  U : Set K
  V : Set S
  openU : IsOpen U
  openV : IsOpen V
  one : 1 ∈ U
  zero : 0 ∈ V
  smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ L x.val.val
  left : ∀ x ∈ U, expo r (L x.val.val) = x
  right : ∀ v ∈ V, L (exp v.val) = v

lemma patch_exists (r : Realizes S K) : Nonempty (PatchData r) := by
  obtain ⟨g,hg⟩ := log_exists ι
  let L : Mat ι → S := S.orthogonalProjectionOnto ∘ g
  have ha : ∀ᶠ x in 𝓝 (1:K), ContDiffAt ℝ ∞ L x.val.val ∧ expo r (L x.val.val) = x := by
    have he : Tendsto (raw (K := K)) (𝓝 1) (𝓝 1) := raw_cont.tendsto _
    have ht : Tendsto (fun x : K => g x.val.val) (𝓝 1) (𝓝 0) := by
      simpa only [log_one hg,Function.comp_def] using!
        ((log_near hg).self_of_nhds.1.continuousAt.tendsto.comp he)
    filter_upwards [(continuous_subtype_val.tendsto (1:K)).eventually (log_skew hg),
      he.eventually (log_near hg),ht.eventually r.local_mem] with x hs h hm
    have hx : g x.val.val ∈ S := hm hs (by
      rw [show RotationGroup.expo ⟨g x.val.val,hs⟩ = x.val from Subtype.ext h.2]
      exact x.property)
    refine ⟨S.orthogonalProjectionOnto.contDiff.contDiffAt.comp _ h.1,?_⟩
    have hl : L x.val.val = (⟨g x.val.val,hx⟩ : S) :=
      S.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,hx⟩
    rw [hl];exact Subtype.ext (Subtype.ext h.2)
  have hb : ∀ᶠ v in 𝓝 (0:S), L (exp v.val) = v := by
    filter_upwards [(continuous_subtype_val.tendsto (0:S)).eventually hg.left] with v hv
    unfold L
    rw [Function.comp_apply]
    erw [hv]
    exact S.orthogonalProjectionOnto_mem_subspace_eq_self _
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ha
  obtain ⟨V,hV,ho',hy⟩ := mem_nhds_iff.mp hb
  exact ⟨⟨L,U,V,ho,ho',hx,hy,fun x h => (hU h).1,fun x h => (hU h).2,fun v h => hV h⟩⟩

end Subrotation

end
end PolarHeat.RotationGroup
