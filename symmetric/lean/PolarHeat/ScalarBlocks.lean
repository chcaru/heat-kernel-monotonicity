/-
Test scalar exponentials by their columns, including the negative scalar in even dimension.
-/
import PolarHeat.ExponentiateBlocks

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

lemma unit_test (A B : Mat ι) (h : ∀ d, A * unitM d d = B * unitM d d) : A = B := by
  ext i j
  simpa [unitM,Matrix.mul_apply,single_apply] using congrArg (fun X => X i j) (h j)

lemma block_scalar (x : W n) (q : ℝ)
    (h : ∀ i, Real.cos (angle x i) = q ∧ Real.sin (angle x i) = 0)
    (g : Fin k → q = 1) : exp (toral n k x).val = q • (1 : Mat (Row n k)) := by
  apply unit_test
  intro d
  rw [Matrix.smul_mul,Matrix.one_mul]
  cases d with
  | inl p =>
    rcases p with ⟨i,b⟩
    have e := left_columns x i (Sum.inl (i,b) : Row n k)
    rw [(h i).1,(h i).2,zero_smul,zero_smul,sub_zero,add_zero] at e
    cases b
    · exact e.1
    exact e.2
  | inr b =>
    rw [g b,one_smul]
    exact left_fix (fixed_column x b _)

lemma block_unit (k : ℕ) (x : W n) :
    exp (toral n k x).val = 1 ↔ ∀ i, Real.cos (angle x i) = 1 := by
  refine ⟨fun h i => block_cos k x i h,fun h => ?_⟩
  have s (i) := Real.sin_sq_add_cos_sq (angle x i)
  have b (i) : Real.sin (angle x i) = 0 := by nlinarith [s i, h i]
  simpa using block_scalar (k := k) x 1 (fun i => ⟨h i,b i⟩) (fun _ => rfl)

end
end PolarHeat.RotationGroup
