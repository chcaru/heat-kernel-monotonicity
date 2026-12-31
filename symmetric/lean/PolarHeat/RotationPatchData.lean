/-
Invert the restricted exponential near the identity by a map smooth in the ambient variables.
-/
import PolarHeat.RotationLogarithm

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

structure PatchData (ι : Type) [Fintype ι] [DecidableEq ι] where
  L : Mat ι → Alg ι
  U : Set (SO ι)
  V : Set (Alg ι)
  openU : IsOpen U
  openV : IsOpen V
  one : 1 ∈ U
  zero : 0 ∈ V
  smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ L x.val
  left : ∀ x ∈ U, expo (L x.val) = x
  right : ∀ v ∈ V, L (exp v.val) = v

lemma patch_exists (ι : Type) [Fintype ι] [DecidableEq ι] : Nonempty (PatchData ι) := by
  obtain ⟨g,hg⟩ := log_exists ι
  let L : Mat ι → Alg ι := (skew ι).orthogonalProjectionOnto ∘ g
  have ha : ∀ᶠ x in 𝓝 (1:SO ι), ContDiffAt ℝ ∞ L x.val ∧ expo (L x.val) = x := by
    filter_upwards [log_skew hg,
      (continuous_subtype_val.tendsto (1:SO ι)).eventually (log_near hg)] with x hx h
    refine ⟨(skew ι).orthogonalProjectionOnto.contDiff.contDiffAt.comp _ h.1,?_⟩
    have hl : L x.val = (⟨g x.val,hx⟩ : Alg ι) :=
      (skew ι).orthogonalProjectionOnto_mem_subspace_eq_self ⟨_,hx⟩
    rw [hl];exact Subtype.ext h.2
  have hb : ∀ᶠ v in 𝓝 (0:Alg ι), L (exp v.val) = v := by
    filter_upwards [(continuous_subtype_val.tendsto (0:Alg ι)).eventually hg.left] with v hv
    unfold L
    rw [Function.comp_apply,hv]
    exact (skew ι).orthogonalProjectionOnto_mem_subspace_eq_self _
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ha
  obtain ⟨V,hV,ho',hy⟩ := mem_nhds_iff.mp hb
  exact ⟨⟨L,U,V,ho,ho',hx,hy,fun x h => (hU h).1,fun x h => (hU h).2,fun v h => hV h⟩⟩

end
end PolarHeat.RotationGroup
