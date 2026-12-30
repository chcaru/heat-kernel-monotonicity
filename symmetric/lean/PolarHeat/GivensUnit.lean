/-
Coordinate rotations on the standard basis, fixing all directions outside their plane.
-/
import PolarHeat.CoordinateGivens
import PolarHeat.RotationColumn

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {p q j : ι}

lemma turn_first (h : p ≠ q) :
    oper ι (turn p q) (unit p) = (1:ℝ) • unit q := by
  ext i
  rw [oper_apply,one_smul]
  simp [turn,single_apply,unit_apply,h.symm,eq_comm (a := i) (b := q)]

lemma turn_second (h : p ≠ q) :
    oper ι (turn p q) (unit q) = -((1:ℝ) • unit p) := by
  rw [turn_flip,map_neg,_root_.neg_apply,turn_first h.symm]

lemma givens_first (h : p ≠ q) (t : ℝ) :
    givens p q t (unit p) = Real.cos t • unit p + Real.sin t • unit q := by
  rw [givens,rotate_vectors (turn_first h) (turn_second h),mul_one]

lemma givens_second (h : p ≠ q) (t : ℝ) :
    givens p q t (unit q) = Real.cos t • unit q + (-Real.sin t) • unit p := by
  rw [givens_swap,givens_first h.symm,Real.cos_neg,Real.sin_neg]

lemma givens_fix (hp : j ≠ p) (hq : j ≠ q) (t : ℝ) : givens p q t (unit j) = unit j := by
  have he : oper ι (turn p q) (unit j) = 0 := by
    ext i
    rw [oper_apply]
    simp [turn,hp.symm,hq.symm]
  exact flow_solution _ (fun _ => unit j)
    (fun s => by rw [he];exact hasDerivAt_const _ _) t

end ThreePlane
end
end PolarHeat
