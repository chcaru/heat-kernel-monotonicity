/-
Double the sum over positive edges to count the ordered pairs of the signed formula.
-/
import PolarHeat.RotationLabels

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

lemma count_edges (f : Fin (n+1) → Fin (n+1) → ℝ) (h : ∀ i j, f i j = f j i) :
    2 * (∑ p : Edges n, f p.val.1 p.val.2) =
        ∑ i, ∑ j, if i = j then 0 else f i j := by
  let S := Finset.univ.filter (fun p : Fin (n+1) × Fin (n+1) => p.1 < p.2)
  have he : (∑ p : Edges n, f p.val.1 p.val.2) =
      ∑ i, ∑ j, if i < j then f i j else 0 := by
    rw [← sum_subtype (p := fun p : Fin (n+1) × Fin (n+1) => p.1 < p.2) S
      (by simp [S]) (fun p => f p.1 p.2)]
    simp only [S,sum_filter,Fintype.sum_prod_type]
  rw [he,two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with e|e|e
  · simp [e,e.ne,not_lt_of_ge e.le]
  · simp [e]
  simp [e,e.ne',not_lt_of_ge e.le,h j i]

end
end PolarHeat.RotationGroup
