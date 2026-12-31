/-
The two columns of the exponential are the ordinary cosine and sine columns.
-/
import PolarHeat.BlockColumns
import PolarHeat.LeftRotation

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

lemma left_columns (x : W n) (i : Fin (n+1)) (d : Row n k) :
    exp (toral n k x).val * unitM (.inl (i,false)) d =
      Real.cos (angle x i) • unitM (.inl (i,false)) d -
        Real.sin (angle x i) • unitM (.inl (i,true)) d ∧
    exp (toral n k x).val * unitM (.inl (i,true)) d =
      Real.cos (angle x i) • unitM (.inl (i,true)) d +
        Real.sin (angle x i) • unitM (.inl (i,false)) d := by
  obtain ⟨h,g⟩ := block_columns x i d
  refine ⟨?_,left_plane g h⟩
  rw [← smul_neg] at h
  simpa only [smul_neg,sub_eq_add_neg] using! left_plane h (by rw [Matrix.mul_neg,g])

lemma block_cos (k : ℕ) (x : W n) (i : Fin (n+1))
    (h : exp (toral n k x).val = 1) : Real.cos (angle x i) = 1 := by
  let d : Row n k := .inl (i,false)
  have e := (left_columns x i d).1
  rw [h,Matrix.one_mul] at e
  simpa [d,unitM,single_apply] using congrArg (fun A => A d d) e.symm

end
end PolarHeat.RotationGroup
