/-
A summable majorant for regular labels after sorting and translation.
-/
import ClassicalGroups.ColumnTax

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def ticket (u : ℝ) (g : Counts n) := D (draw g)^2 * exp (-(u/n)*charge g)
def fuel (u : ℝ) := exp (-(u-1))

theorem ticket_nonneg (u : ℝ) (g : Counts n) : 0 ≤ ticket u g := by
  unfold ticket;positivity

theorem combine (u : ℝ) (f g : Counts n) :
    ticket u (f+g) ≤ ticket u f * ticket u g := by
  unfold ticket
  rw [draw_add,charge_add,mul_add,exp_add,mul_mul_mul_comm (D _^2) (exp _),← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nonneg_D _)
    (D_mul (draw_mono f) (draw_mono g)) 2) (by positivity)

theorem overhead (hn : 0 < n) {u : ℝ} (hu : 128 ≤ u) (g : Counts n) :
    ticket u g ≤ (activity (fuel u) (firstPart u g) * activity (fuel u) (secondPart u g)) *
      tails (tall u g) := by
  have hf : ticket u (top u g) ≤ activity (fuel u) (firstPart u g) := by
    rw [ticket,top_weight,mul_comm]
    exact mul_le_mul_of_nonneg_right (thin_all hn _ (fun k hk => by simp [top,hk])) (sq_nonneg _)
  have hb : ticket u (bottom u g) ≤ activity (fuel u) (secondPart u g) := by
    rw [ticket,bottom_weight,mul_comm]
    exact mul_le_mul_of_nonneg_right (thin_all hn _ (fun k hk => by simp [bottom,hk])) (sq_nonneg _)
  have hh := thick_all hn hu (tall u g) (fun k hk => by simp [tall,hk])
  conv_lhs => rw [← split u g]
  exact (combine u _ _).trans (mul_le_mul
    ((combine u _ _).trans (mul_le_mul hf hb (ticket_nonneg _ _) (hf.trans' (ticket_nonneg _ _))))
    hh (ticket_nonneg _ _) (mul_nonneg (active (exp_pos _).le _) (active (exp_pos _).le _)))

theorem heat_ticket (hn : 0 < n) {u : ℝ} (hu : 0 < u) (g : Counts n) :
    Transitions.mass (u/n) (base n + draw g) ≤ ticket u g / n.factorial := by
  rw [Transitions.mass,ticket,D,sq_abs]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (sq_nonneg _)) (by positivity)
  exact mul_le_mul_of_nonpos_left (estimate hn g).1 (neg_nonpos.mpr (by positivity))
end
end HeatKernel.FirstFoot.LateTime
