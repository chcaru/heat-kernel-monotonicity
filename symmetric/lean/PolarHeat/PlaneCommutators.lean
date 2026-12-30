/-
The four-index commutation law for oriented coordinate planes.
-/
import PolarHeat.PlaneGenerator

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 600000 in
theorem turn_bracket (p q a b : ι) :
    ⁅turn p q,turn a b⁆ =
      ((if p = a then turn q b else 0) - (if q = a then turn p b else 0)) +
      ((if p = b then turn a q else 0) - (if q = b then turn a p else 0)) := by
  simp only [Ring.lie_def,turn,sub_mul,mul_sub,unit_mul,
    eq_comm (a := a) (b := p),eq_comm (a := b) (b := p),
    eq_comm (a := a) (b := q),eq_comm (a := b) (b := q)]
  split_ifs <;> abel

end ThreePlane
end
end PolarHeat
