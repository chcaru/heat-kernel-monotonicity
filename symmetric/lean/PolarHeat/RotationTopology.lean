/-
Orthogonality, continuity and compactness of the real special orthogonal group.
-/
import PolarHeat.RotationExponential

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

lemma right_inverse (x : SO ι) : x.val * x.valᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp x.2).1

lemma left_inverse (x : SO ι) : x.valᵀ * x.val = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp x.2).1

lemma inv_val (x : SO ι) : (x⁻¹).val = x.valᵀ := by
  change star x.val = _
  rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]

scoped instance rotations_topological : IsTopologicalGroup (SO ι) where
  continuous_inv := by
    have he : Continuous (fun x : SO ι => (x.val)ᴴ) :=
      (continuous_subtype_val : Continuous fun x : SO ι => x.val).matrix_conjTranspose
    exact he.subtype_mk (fun x => (x⁻¹).property)

lemma norm_square (x : SO ι) : ‖x.val‖^2 = Fintype.card ι := by
  rw [frobenius_sq,right_inverse,trace_one]

scoped instance rotations_compact : CompactSpace (SO ι) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0:Mat ι) (Real.sqrt (Fintype.card ι))).of_isClosed_subset
    (Grassmann.rotation_closed ι) ?_
  intro A ha
  rw [Metric.mem_closedBall,dist_zero_right,← norm_square (⟨A,ha⟩ : SO ι),Real.sqrt_sq (norm_nonneg _)]

end
end PolarHeat.RotationGroup
