/-
The actual integral axes have length two pi times the square root of two.
-/
import PolarHeat.BlockColumns
import PolarHeat.SignedWeights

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

def turnLength : ℝ := Real.sqrt 2 * (2 * Real.pi)

lemma turnLength_pos : 0 < turnLength := by unfold turnLength; positivity

def steps (n : ℕ) (i : Fin (n+1)) : W n := EuclideanSpace.single i turnLength

lemma steps_chart (n : ℕ) : Chart (turnLength^2) (steps n) := by
  have sz (i) : ‖steps n i‖^2 = turnLength^2 := by
    simp [steps]
  refine ⟨⟨⟨fun i => (sz i).symm ▸ sq_pos_of_pos turnLength_pos, ?_⟩,sz⟩, ?_⟩
  · intro i j h
    simp [steps,EuclideanSpace.inner_single_left,h]
  have q : (PolarHeat.space (steps n))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    ext i
    have he := ((PolarHeat.space (steps n)).mem_orthogonal v).mp hv (steps n i)
      (Submodule.subset_span (Set.mem_range_self i))
    rw [steps,EuclideanSpace.inner_single_left,conj_trivial] at he
    exact (mul_eq_zero.mp he).resolve_left turnLength_pos.ne'
  rw [← (PolarHeat.space (steps n)).orthogonal_orthogonal,q]
  simp

lemma steps_entry (x : W n) (i) : ClassicalType.entry (turnLength^2) (steps n) x i =
    x i / turnLength := by
  rw [ClassicalType.entry,Square.coord,steps,EuclideanSpace.inner_single_left,conj_trivial]
  have := turnLength_pos
  field_simp

end
end PolarHeat.RotationGroup
