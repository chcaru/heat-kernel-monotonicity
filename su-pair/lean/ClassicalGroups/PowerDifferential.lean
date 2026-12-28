/-
Differentiating matrix powers and their traces. The noncommuting
product rule is used before any contraction.
-/
import ClassicalGroups.MomentsOp

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

def realTr : Op E →L[ℝ] ℝ :=
  Complex.reCLM.comp ((LinearMap.toContinuousLinearMap tr).restrictScalars ℝ)

theorem realTr_deriv {u : ℝ → Op E} {v : Op E} {s : ℝ} (h : HasDerivAt u v s) :
    HasDerivAt (fun t => (tr (u t)).re) (tr v).re s :=
  (realTr (E := E)).hasFDerivAt.comp_hasDerivAt s h

theorem moment_reg {T : Anti E} (k : ℕ) : Regular 2 (fun P : group T => moment P k) := by
  refine ⟨fun A => realTr (blockOp A ^ k) / 2, ?_, fun _ => rfl⟩
  have hs : ContDiff ℝ 2 (star : Op E → Op E) := (starL' ℝ (A := Op E)).contDiff
  have hb : ContDiff ℝ 2 (blockOp (E := E)) :=
    ((contDiff_const (c := (1/4:ℂ))).smul ((contDiff_id.add hs).add
      (contDiff_const (c := 2 • (1:Op E)))))
  exact (realTr.contDiff.comp (hb.pow k)).div_const _

def dPower (A V : Op E) (k : ℕ) := ∑ i ∈ range k, A^i * V * A^(k-1-i)

omit [FiniteDimensional ℂ E] in
theorem dPower_step (A V : Op E) (k : ℕ) :
    dPower A V (k+1) = dPower A V k * A + A^k * V := by
  rw [dPower,dPower,sum_range_succ,sum_mul]
  simp only [Nat.add_sub_cancel,tsub_self,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc (A^i * V),← pow_succ,show k-1-i+1 = k-i by have := mem_range.mp hi; omega]

omit [FiniteDimensional ℂ E] in
theorem pow_deriv {u : ℝ → Op E} {v : Op E} {s : ℝ} (h : HasDerivAt u v s) (k : ℕ) :
    HasDerivAt (fun t => u t ^ k) (dPower (u s) v k) s := by
  induction k with
  | zero => simp only [dPower,pow_zero,range_zero,sum_empty]; exact hasDerivAt_const _ _
  | succ k ih => simp only [pow_succ,dPower_step]; exact ih.fun_mul h

omit [FiniteDimensional ℂ E] in
theorem tr_pow_deriv (A V : Op E) (k : ℕ) :
    tr (dPower A V (k+1)) = (k+1:ℂ) * tr (A^k * V) := by
  rw [dPower,map_sum]
  have h (i) (hi : i ∈ range (k+1)) : tr (A^i * V * A^(k+1-1-i)) = tr (A^k * V) := by
    rw [tr_cycle,← pow_add,show k+1-1-i+i = k by have := mem_range.mp hi; omega]
  rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
end Polar
end
end HeatKernel.ClassicalGroups
