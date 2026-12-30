/-
Read a Euclidean operator on standard basis vectors as columns of its matrix.
-/
import PolarHeat.GrassmannAmbientMatrix
import PolarHeat.VectorRotationFlow

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def unit (i : ι) := EuclideanSpace.single i (1:ℝ)

omit [Fintype ι] in
lemma unit_apply (i j : ι) : unit i j = if j = i then 1 else 0 := by
  simp [unit]

lemma oper_apply (A : Matrix ι ι ℝ) (i j : ι) : oper ι A (unit j) i = A i j := by
  change (A *ᵥ (unit j).ofLp) i = _
  simp [mulVec,dotProduct,unit_apply]

lemma mat_apply {s : ℕ} (A : Op (Space s)) (i j : Index s) :
    mat A i j = A (unit j) i := by
  rw [← oper_apply (mat A) i j,mat,StarAlgEquiv.apply_symm_apply]

end ThreePlane
end
end PolarHeat
