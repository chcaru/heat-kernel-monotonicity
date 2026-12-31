/-
Compactness follows by checking the defining equations at each fixed test matrix.
-/
import PolarHeat.RotationStabilizer

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

variable {S : Submodule ℝ (Mat ι)} {C D : Mat ι}

lemma closed_commuting (C : Mat ι) : IsClosed {x : SO ι | Commute C x.val} :=
  isClosed_eq (continuous_const.mul continuous_subtype_val) (continuous_subtype_val.mul continuous_const)

lemma continuous_conjAct (A : Mat ι) : Continuous (fun x : SO ι => conjAct x A) :=
  by
    haveI : IsTopologicalGroup (SO ι) := rotations_topological
    exact (continuous_subtype_val.mul continuous_const).mul (continuous_subtype_val.comp ContinuousInv.continuous_inv)

theorem closed_stabilizer (S : Submodule ℝ (Mat ι)) (C D : Mat ι) :
    IsClosed (stabilizer S C D : Set (SO ι)) := by
  apply (closed_commuting C).inter
  apply (closed_commuting D).inter
  change IsClosed {x : SO ι | ∀ A, S.starProjection (conjAct x A) = conjAct x (S.starProjection A)}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun A =>
    isClosed_eq (S.starProjection.continuous.comp (continuous_conjAct A)) (continuous_conjAct _)

theorem compact_stabilizer (S : Submodule ℝ (Mat ι)) (C D : Mat ι) :
    CompactSpace (stabilizer S C D) :=
  by
    haveI : CompactSpace (SO ι) := rotations_compact
    exact isCompact_iff_compactSpace.mp (closed_stabilizer S C D).isCompact

end
end PolarHeat.RotationGroup
