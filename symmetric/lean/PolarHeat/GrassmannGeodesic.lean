/-
The standard matrix exponential and its oriented columns on a diagonal geodesic.
-/
import PolarHeat.GrassmannDiagonal
import PolarHeat.GrassmannOrthonormalFrame

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

def motion (Z : Tangent s) : Op (Space s) :=
  NormedSpace.exp (oper (Index s) (block Z))

def point (Z : Tangent s) : Frame s := frame (motion Z)

lemma motion_mem (Z : Tangent s) : motion Z ∈ unitary (Op (Space s)) := by
  rw [motion,← finish];exact (block_skew Z).orthogonal _

lemma point_stiefel (Z : Tangent s) : Stiefel (point Z) :=
  frame_stiefel (motion_mem Z)

lemma axes_point (s : ℕ) (z : Fin 3 → ℝ) (k : Index s) (i : Fin 3) :
    point (axes s z) k i = (if k = top s i then Real.cos (z i) else 0) +
      (if k = bottom s i then Real.sin (z i) else 0) := by
  rw [point,frame,first_column,mat_apply,motion,← finish]
  change flow (oper (Index s) (block (axes s z))) 1 (unit (top s i)) k = _
  rw [rotate_vectors (act_top s z i) (act_bottom s z i),one_mul]
  simp [unit_apply]

end ThreePlane
end
end PolarHeat
