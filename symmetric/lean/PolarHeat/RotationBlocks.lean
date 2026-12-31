/-
Canonical commuting two by two blocks, with k spare directions.
-/
import PolarHeat.BladeBracket
import PolarHeat.BladeSpan
import PolarHeat.SignedSupport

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

abbrev W (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))
abbrev Row (n k : ℕ) := (Fin (n+1) × Bool) ⊕ Fin k

def axis (k : ℕ) (i : Fin (n+1)) : Alg (Row n k) :=
  blade (.inl (i,false)) (.inl (i,true))

lemma axis_dot (k : ℕ) (i j : Fin (n+1)) :
    ⟪axis k i,axis k j⟫ = if i = j then 2 else 0 := by
  rw [axis, axis, blade_pair]
  by_cases h : i = j
  · simp [h]
  simp [h,Ne.symm h]

lemma axis_commute (k : ℕ) (i j : Fin (n+1)) : Commute (axis k i).val (axis k j).val := by
  change _ * _ = _ * _
  rw [← sub_eq_zero, ← Ring.lie_def,axis,axis,turn]
  by_cases h : i = j <;> simp [h]

def diagonal (k : ℕ) (x : W n) : Alg (Row n k) :=
  ∑ i, (x i / Real.sqrt 2) • axis k i

end
end PolarHeat.RotationGroup
