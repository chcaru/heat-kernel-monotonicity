/-
Axiom audit.

`lake env lean Audit.lean` prints the axiom dependencies of every headline
theorem.  A trustworthy result depends on exactly the three standard axioms

    propext, Classical.choice, Quot.sound

and in particular NOT on `sorryAx`.  If `sorryAx` ever appears below, the
proof is incomplete and the result must not be cited.
-/

import HeatKernel

open HeatKernel

#print axioms HeatKernel.xstar_sum
#print axioms HeatKernel.xstar_minimal
#print axioms HeatKernel.S_xstar_eq
#print axioms HeatKernel.S_xstar_closed_form
#print axioms HeatKernel.S_xstar_neg
#print axioms HeatKernel.counterexample
#print axioms HeatKernel.counterexample_pad
#print axioms HeatKernel.not_isMinimalDirection_four
#print axioms HeatKernel.S_pos_somewhere
#print axioms HeatKernel.isMinimalDirection_of_centered
#print axioms HeatKernel.abs_le_sq_int
#print axioms HeatKernel.cos_two_neg
#print axioms HeatKernel.sin_four_neg
