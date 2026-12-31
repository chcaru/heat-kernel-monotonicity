/-
Uniqueness of the small logarithm forces it to lie in the negative eigenspace.
-/
import PolarHeat.TwistedExponential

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

lemma local_mem (r : Twist S) : ∀ᶠ u : Alg ι in 𝓝 0,
    expo u ∈ r.orbit → u.val ∈ S := by
  obtain ⟨g,hg⟩ := log_exists ι
  have ht : Tendsto (fun u => (r.θ u).val) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using! (continuous_subtype_val.comp r.θ.continuous).tendsto 0
  have hn : Tendsto (fun u : Alg ι => (-u).val) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using! (continuous_subtype_val.comp (continuous_neg (G:=Alg ι))).tendsto 0
  filter_upwards [ht.eventually hg.left,hn.eventually hg.left] with u hu hv
  intro hi
  have he : expo (r.θ u) = expo (-u) := by
    rw [← r.exp_map,exp_neg]
    exact inverse (r:=r) ⟨_,hi⟩
  rw [← r.minus]
  exact Subtype.ext (hu.symm.trans ((congrArg (fun A : SO ι => g A.val) he).trans hv))

lemma local_matrix (r : Twist S) : ∀ᶠ A : Mat ι in 𝓝 0,
    ∀ h : A ∈ skew ι, expo ⟨A,h⟩ ∈ r.orbit → A ∈ S := by
  obtain ⟨U,hU,ho,hz⟩ := _root_.mem_nhds_iff.mp r.local_mem
  obtain ⟨W,hw,hwe⟩ := isOpen_induced_iff.mp ho
  subst U
  filter_upwards [hw.mem_nhds (show (0:Mat ι) ∈ W from hz)] with A ha
  exact fun h => hU (show (⟨A,h⟩:Alg ι) ∈ Subtype.val ⁻¹' W from ha)

end Twist

end
end PolarHeat.RotationGroup
