/-
The change of Casimir in a selected step and its conditional moments.
-/
import ClassicalGroups.SizeProduct

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def total (m : Fin n → ℤ) := ∑ i, Moves.scalar m i
def change (m : Fin n → ℤ) (i : Fin n) := casimir (step m i) - casimir m
def constant (m : Fin n → ℤ) := 1 - (2 * total m + 1) / n

theorem step_sum (m : Fin n → ℤ) (i : Fin n) :
    ∑ j, step m i j = ∑ j, m j + 1 := by simp [step,sum_add_distrib]

theorem step_squares (m : Fin n → ℤ) (i : Fin n) :
    squares (step m i) = squares m + (2*(m i:ℝ)+1) := by
  have he : ∀ j, (step m i j:ℝ)^2 =
      (m j:ℝ)^2 + if j = i then (2*(m i:ℝ)+1) else 0 := by
    intro j
    by_cases h : j = i
    · subst j;simp [step];ring
    simp [step,h]
  simp [squares,he,sum_add_distrib]

theorem change_formula (m : Fin n → ℤ) (i : Fin n) :
    change m i = 2 * Moves.scalar m i + constant m := by
  simp only [change,casimir,step_sum,step_squares,constant,total,Moves.scalar,
    Int.cast_add,Int.cast_one,Int.cast_sum]
  ring

theorem scalar_inj (hm : Function.Injective m) : Function.Injective (Moves.scalar m) :=
  fun _ _ h => hm (Int.cast_injective (show (m _:ℝ) = ↑(m _) from h))

theorem conditional (hm : Function.Injective m) (hn : 0 < n) :
    ∑ j, A (Moves.scalar m) univ j = (n:ℝ) ∧
    ∑ j, A (Moves.scalar m) univ j * change m j = n * first n ∧
    ∑ j, A (Moves.scalar m) univ j * change m j^2 =
      n * (first n)^2 + 4*casimir m := by
  obtain ⟨h0,h1,h2⟩ := three_moments univ (scalar_inj hm)
  simp only [card_univ,Fintype.card_fin] at h0 h1 h2
  have h : (n:ℝ) ≠ 0 := by positivity
  refine ⟨h0,?_,?_⟩
  · simp only [change_formula,mul_add,mul_left_comm _ (2:ℝ),sum_add_distrib,
      ← mul_sum,← sum_mul,h1,h0,first,constant,total]
    field_simp;ring
  have hh (i : Fin n) :
      A (Moves.scalar m) univ i * change m i ^2 =
      4*(A (Moves.scalar m) univ i * Moves.scalar m i ^2) +
      4*(A (Moves.scalar m) univ i * Moves.scalar m i)*constant m +
      A (Moves.scalar m) univ i * constant m ^ 2 := by
    rw [change_formula];ring
  simp only [hh,sum_add_distrib,← sum_mul,← mul_sum,h2,h1,h0,first,constant,total,
    casimir,rhoSq,Int.cast_sum,squares]
  simp only [Moves.scalar]
  field_simp;ring
end
end HeatKernel.FirstFoot.Moves
