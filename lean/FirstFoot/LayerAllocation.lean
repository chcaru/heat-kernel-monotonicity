/-
Allocate one adverse difference over a family of nested blocks.
-/
import FirstFoot.DropCost

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pressure

variable {I : Finset ℕ} {δ H : ℕ → ℝ} {a b c : ℝ}

theorem loss_add (ha : 0 ≤ a) (hb : 0 ≤ b) :
    loss (a+b) ≤ loss a+loss b := by
  have h := mul_nonneg (loss_nonneg ha) (loss_nonneg hb)
  simp only [loss, neg_add, exp_add] at *
  linarith only [h]

theorem loss_sum (hδ : ∀ i ∈ I, 0 ≤ δ i) :
    loss (∑ i ∈ I, δ i) ≤ ∑ i ∈ I, loss (δ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [loss]
  | @insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have h : ∀ j ∈ I, 0 ≤ δ j := fun j hj => hδ j (mem_insert_of_mem hj)
    exact (loss_add (hδ i (mem_insert_self _ _)) (sum_nonneg h)).trans
      (add_le_add le_rfl (ih h))

theorem allocate (hi : I.Nonempty)
    (hδ : ∀ i ∈ I, 0 ≤ δ i) (hh : ∀ i ∈ I, 0 ≤ H i)
    (h : b ≤ ∑ i ∈ I, δ i) (hc : ∀ i ∈ I, c ≤ H i*loss b) :
    c ≤ ∑ i ∈ I, H i*loss (δ i) := by
  obtain ⟨j,hj,hm⟩ := I.exists_min_image H hi
  have h₁ : loss b ≤ loss (∑ i ∈ I, δ i) :=
    sub_le_sub le_rfl (exp_le_exp.mpr (neg_le_neg h))
  apply (hc j hj).trans
  apply (mul_le_mul_of_nonneg_left (h₁.trans (loss_sum hδ)) (hh j hj)).trans
  rw [mul_sum]
  exact sum_le_sum fun i he =>
    mul_le_mul_of_nonneg_right (hm i he) (loss_nonneg (hδ i he))

end Pressure

end
end HeatKernel.FirstFoot
