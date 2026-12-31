/-
The constrained normalizer has no infinitesimal directions beyond the prescribed algebra.
-/
import PolarHeat.ConstrainedAlgebra

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

theorem Constrained.recognize (h : Constrained S C D) (ha : A ∈ skew ι) (hc : Commute C A)
    (hd : Commute D A) (hn : ∀ Z ∈ S, ⁅A,Z⁆ ∈ S) : A ∈ S := by
  let B := S.starProjection A
  have hb : B ∈ S := S.starProjection_apply_mem _
  have hp : A-B ∈ Sᗮ := S.sub_starProjection_mem_orthogonal _
  have ht : A-B = 0 := by
    apply h.central ((skew ι).sub_mem ha (h.skewed hb))
      (hc.sub_right (h.constraints hb).1) (hd.sub_right (h.constraints hb).2)
    apply orthogonal_commute h hp
    intro Z hZ
    rw [sub_eq_add_neg,Bracket.add_left,Bracket.neg_left]
    exact S.add_mem (hn Z hZ) (S.neg_mem (h.closed hb hZ))
  exact (sub_eq_zero.mp ht).symm ▸ hb

end
end PolarHeat.RotationGroup
