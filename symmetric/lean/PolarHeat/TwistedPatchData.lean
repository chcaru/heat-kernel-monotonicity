/-
A smooth inverse to the Cartan exponential near the identity.
-/
import PolarHeat.TwistedLogLocal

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
namespace Twist
variable {r : Twist S}

structure PatchData (r : Twist S) where
  L : Mat ι → S
  U : Set r.Space
  V : Set S
  openU : IsOpen U
  openV : IsOpen V
  one : r.origin ∈ U
  zero : 0 ∈ V
  smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ L x.val.val
  left : ∀ x ∈ U, travel r (L x.val.val) = x
  right : ∀ v ∈ V, L (exp v.val) = v

lemma patch_exists (r : Twist S) : Nonempty (PatchData r) := by
  obtain ⟨g,hg⟩ := log_exists ι
  let L : Mat ι → S := S.orthogonalProjectionOnto ∘ g
  have ha : ∀ᶠ x in 𝓝 (r.origin), ContDiffAt ℝ ∞ L x.val.val ∧ travel r (L x.val.val) = x := by
    have he : Tendsto (raw (r := r)) (𝓝 r.origin) (𝓝 1) := raw_cont.tendsto _
    have ht : Tendsto (fun x : r.Space => g x.val.val) (𝓝 r.origin) (𝓝 0) := by
      simpa only [log_one hg,Function.comp_def] using!
        ((log_near hg).self_of_nhds.1.continuousAt.tendsto.comp he)
    filter_upwards [(continuous_subtype_val.tendsto (r.origin)).eventually (log_skew hg),
      he.eventually (log_near hg),ht.eventually r.local_matrix] with x hs h hm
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
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp ha
  obtain ⟨V,hV,ho',hy⟩ := _root_.mem_nhds_iff.mp hb
  exact ⟨⟨L,U,V,ho,ho',hx,hy,fun x h => (hU h).1,fun x h => (hU h).2,fun v h => hV h⟩⟩

end Twist

end
end PolarHeat.RotationGroup
