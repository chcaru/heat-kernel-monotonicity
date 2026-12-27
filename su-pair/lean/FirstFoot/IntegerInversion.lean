/-
The raw edge profile descends to the circle and respects orientation reversal.
-/
import FirstFoot.IntegerProfile

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

theorem rawZ_period (m : ℕ) (ht : 0 < T) (D : ℝ) :
    Function.Periodic (fun i => rawZ m i T D) (↑(m+1:ℕ):ℤ) := by
  intro j
  dsimp only [rawZ]
  conv => rhs; rw [SlopeLimit.period m ht D j,← mul_assoc,← exp_add]
  push_cast
  congr 3
  field_simp
  ring

theorem rawZ_reverse (m : ℕ) (ht : 0 < T) (D : ℝ) (j : ℤ) :
    rawZ m (m-j) T (1-D) = rawZ m j T D := by
  rw [rawZ,rawZ,reverse_period m ht,← mul_assoc,← exp_add,mul_one_sub,sin_pi_sub]
  push_cast
  congr 3
  field_simp
  ring

end SignedChange

end
end HeatKernel.FirstFoot
