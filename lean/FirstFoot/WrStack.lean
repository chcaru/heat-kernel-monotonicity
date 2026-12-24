/-
Consecutive derivative orders and the first two rows of a raised list.
-/
import FirstFoot.WrSheet

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

variable {n m : ℕ}

def consecutive (n : ℕ) : Orders n := fun i => n-1-i.val
def top (n a : ℕ) : Orders (n+1) := Fin.cons a (consecutive n)
def pair (n a b : ℕ) : Orders (n+2) := Fin.cons a (top n b)

@[simp] theorem top_zero (a : ℕ) : top n a 0 = a := Fin.cons_zero _ _
@[simp] theorem top_succ (a : ℕ) (i : Fin n) :
    top n a i.succ = consecutive n i := Fin.cons_succ _ _ _
@[simp] theorem pair_zero (a b : ℕ) : pair n a b 0 = a := Fin.cons_zero _ _
@[simp] theorem pair_succ (a b : ℕ) (i : Fin (n+1)) :
    pair n a b i.succ = top n b i := Fin.cons_succ _ _ _

theorem cons_top (n : ℕ) : consecutive (n+1) = top n n := by
  funext i
  cases i using Fin.cases
  · simp [consecutive]
  · rw [top_succ]
    simp only [consecutive,Fin.val_succ]
    omega

theorem top_pair (n a : ℕ) : top (n+1) a = pair n a n := by
  unfold top
  rw [cons_top]
  rfl

def stack (n : ℕ) (p : Bank m) := p ∘ consecutive n

theorem top_eq (p : Bank m) (a : ℕ) :
    p ∘ top n a = head (p a) (stack n p) := by
  funext i
  cases i using Fin.cases <;> simp [stack]

theorem pair_eq (p : Bank m) (a b : ℕ) :
    p ∘ pair n a b = head (p a) (head (p b) (stack n p)) := by
  funext i
  cases i using Fin.cases
  · simp
  next i =>
    simpa only [Function.comp_apply,pair_succ,rest] using congrFun (top_eq (n := n) p b) i

theorem shift_top (a d : ℕ) :
    shift d (top n a) 0 = top n (a+d) := by
  funext i
  cases i using Fin.cases <;> simp [shift]

theorem shift_pair (a b d : ℕ) :
    shift d (pair n a b) (0 : Fin (n+1)).succ = pair n a (b+d) := by
  funext i
  cases i using Fin.cases
  · simp [shift]
  next i => cases i using Fin.cases <;> simp only [shift,Function.update_apply,
    Fin.succ_inj,Fin.succ_ne_zero,↓reduceIte,pair_succ,top_zero,top_succ]

theorem vanishing (p : Bank n) (w : Orders n) (d : ℕ) {i j : Fin n}
    (h : j ≠ i) (he : w j = w i+d) : minor p (shift d w i) = 0 := by
  refine Matrix.det_zero_of_row_eq (M := Matrix.of (p ∘ shift d w i)) h ?_
  change p (shift d w i j) = p (shift d w i i)
  rw [shift,Function.update_of_ne h,Function.update_self,he]

end Wronskians

end
end HeatKernel.FirstFoot
