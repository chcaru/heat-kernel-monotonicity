/-
An involution on representatives. The recentering by one is forced by the choice of residue strip.
-/
import ClassicalGroups.MomentStep

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def backward (m : Label n) (i : Fin n) : Label n :=
  ⟨fun j => -(step m.val i j) + 1,by
    rw [sum_add_distrib,sum_neg_distrib,step_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    have := m.property;omega⟩

theorem backward_step (m : Label n) (i : Fin n) :
    step (backward m i).val i = fun j => -m.val j + 1 := by
  funext j
  simp only [backward,step]
  ring

theorem involution (i : Fin n) : Function.Involutive (fun m : Label n => backward m i) := by
  intro m
  refine Subtype.ext (funext fun j => ?_)
  change -step (backward m i).val i j + 1 = m.val j
  rw [backward_step];ring

theorem reflected (m : Fin n → ℤ) : casimir (-m) = casimir m := by
  simp [casimir,squares,sum_neg_distrib]

theorem returns (m : Label n) (i : Fin n) :
    casimir (backward m i).val = casimir (step m.val i) := by
  exact (energy_shift (Fin.pos i) (-(step m.val i)) 1).trans (reflected _)

theorem reversed (m : Label n) (i : Fin n) :
    change (backward m i).val i = -change m.val i := by
  rw [change,returns,backward_step,show (fun j => -m.val j+1) = (fun j => (-m.val) j+1) by rfl,
    energy_shift (Fin.pos i),reflected,change,neg_sub]

def joint (t : ℝ) (m : Label n) (i : Fin n) :=
  size m.val * size (step m.val i) * exp (-t*casimir m.val) / n.factorial

theorem joint_pos (t : ℝ) (m : Label n) (i : Fin n) : 0 ≤ joint t m i :=
  div_nonneg (mul_nonneg (nonneg_step _ _) (exp_pos _).le) (by positivity)

theorem joint_balance (t : ℝ) (m : Label n) (i : Fin n) :
    joint t (backward m i) i = joint t m i * exp (-t*change m.val i) := by
  have h : size (backward m i).val * size (step (backward m i).val i) =
      size m.val * size (step m.val i) := by
    rw [backward_step]
    change size (fun j => (-step m.val i) j + 1) * size (fun j => (-m.val) j + 1) = _
    rw [size_shift,size_shift,reflect_product,mul_comm]
  rw [joint,joint,h,returns,div_mul_eq_mul_div,mul_assoc _ (exp _) (exp _),← exp_add,change]
  ring_nf
end
end HeatKernel.FirstFoot.Moves
