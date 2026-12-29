/-
Moving a factor of two from one argument of the commutator to the other.
-/
import PolarHeat.FlatShift

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [MetricSpace X] {S : Symmetries X}
    {L : Submodule ℤ V} {M : LocalFlats X L} {a : X} {f : V → X}


namespace Transvection
variable (T : Transvection M)

lemma swap (x y : V) :
    T.shift y * T.shift x * T.defect x y = T.shift x * T.shift y := by
  rw [defect,mul_inv_cancel_left]

lemma twice_left (x y : V) : T.defect (x+x) y = T.defect x y * T.defect x y := by
  apply mul_left_cancel (a := T.shift y * T.shift (x+x))
  rw [T.swap,← T.twice]
  symm
  rw [← mul_assoc,← mul_assoc, mul_assoc (T.shift y * T.shift x),
    ← T.central,← mul_assoc,T.swap,mul_assoc, mul_assoc (T.shift x)]
  rw [← mul_assoc (T.shift y),T.swap,mul_assoc]

lemma twice_right (x y : V) : T.defect x (y+y) = T.defect x y * T.defect x y := by
  apply mul_left_cancel (a := T.shift (y+y) * T.shift x)
  rw [T.swap,← T.twice]
  symm
  rw [← mul_assoc,mul_assoc (T.shift y) (T.shift y) (T.shift x),
    mul_assoc (T.shift y) (T.shift y * T.shift x),T.swap,← mul_assoc,mul_assoc (T.shift y * T.shift x),
    ← T.central,← mul_assoc,T.swap,mul_assoc]

theorem move (x y : V) :
    T.defect x y = T.defect (x+x) ((1/2:ℝ) • y) := by
  rw [T.twice_left,← T.twice_right,show (1/2:ℝ) • y + (1/2:ℝ) • y = y by module]

end Transvection
end
end PolarHeat
