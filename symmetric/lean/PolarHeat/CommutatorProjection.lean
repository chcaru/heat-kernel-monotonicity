/-
Equivalence between the infinitesimal normalizer condition and commutation with the orthogonal projection.
-/
import PolarHeat.ConstrainedNormalizer
import PolarHeat.ConjugationFlow

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

lemma ad_projection (ha : A ∈ skew ι) :
    Commute S.starProjection (commutator (Mat ι) A) ↔ ∀ Z ∈ S, ⁅A,Z⁆ ∈ S := by
  constructor
  · intro h Z hZ
    have he := DFunLike.congr_fun h.eq Z
    change S.starProjection (commutator (Mat ι) A Z) = commutator (Mat ι) A (S.starProjection Z) at he
    rw [Submodule.starProjection_eq_self_iff.mpr hZ,commutator_apply] at he
    exact Submodule.starProjection_eq_self_iff.mp he
  intro h
  change _ * _ = _ * _
  ext1 Z
  change S.starProjection (commutator (Mat ι) A Z) = commutator (Mat ι) A (S.starProjection Z)
  rw [commutator_apply,commutator_apply]
  apply Submodule.eq_starProjection_of_mem_orthogonal (h _ (S.starProjection_apply_mem Z))
  rw [← commutator_apply,← commutator_apply,← map_sub,commutator_apply]
  refine (S.mem_orthogonal _).mpr (fun T hT => ?_)
  have e : ⟪⁅A,T⁆,Z-S.starProjection Z⟫ = -⟪T,⁅A,Z-S.starProjection Z⁆⟫ :=
    action_skew ⟨A,ha⟩ _ _
  exact neg_eq_zero.mp (e.symm.trans ((S.mem_orthogonal _).mp
    (S.sub_starProjection_mem_orthogonal Z) _ (h _ hT)))

end
end PolarHeat.RotationGroup
