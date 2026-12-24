/-
The common group at zero and the extra columns at a single turn.
-/
import FirstFoot.GaussTurn

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

variable {m : ℕ}

def common (m σ : ℕ) : Heat m where
  p t x k j := column σ 0 t x (consecutive m j) k
  space ht x k j := shift_space σ _ ht x (consecutive m j) k
  path ht h k j := shift_path σ _ ht h (consecutive m j) k

def prepend (f : Heat m) (σ : ℕ) (y : ℝ) (r : ℕ) : Heat (m+1) where
  p t x k := Fin.cons (column σ y t x r k) (f.p t x k)
  space ht x k j := by
    cases j using Fin.cases
    · simp only [Fin.cons_zero]
      exact shift_space _ _ ht _ _ _
    · simp only [Fin.cons_succ]
      exact f.space ht x k _
  path ht h k j := by
    cases j using Fin.cases
    · simp only [Fin.cons_zero]
      exact shift_path _ _ ht h _ _
    · simp only [Fin.cons_succ]
      exact f.path ht h k _

def bank (m σ : ℕ) (y : ℝ) : (r : ℕ) → Heat (m+r)
  | 0 => common m σ
  | r+1 => prepend (bank m σ y r) σ y r

theorem trim (f : Heat m) (σ : ℕ) (y : ℝ) (r : ℕ) :
    (prepend f σ y r).trim = f := by
  rfl

theorem strip_turn (m σ : ℕ) (y : ℝ) (r : ℕ) :
    (bank m σ y (r+1)).trim = bank m σ y r := by
  rw [bank,trim]

theorem skip (f : Heat m) (σ : ℕ) (y : ℝ) (r q : ℕ) :
    (prepend (prepend f σ y r) σ y q).tangent = prepend f σ y q := by
  suffices ∀ (g h : Heat (m+1)), g.p = h.p → g = h by
    apply this
    funext t x k j
    cases j using Fin.cases <;>
      simp only [Heat.tangent,Heat.select,Function.comp_apply,Fin.succ_succAbove_zero,
        Fin.succ_succAbove_succ,Fin.succAbove_zero,prepend,Fin.cons_zero,Fin.cons_succ]
  intro g h he
  cases g
  cases h
  congr

end Gaussian

end
end HeatKernel.FirstFoot
