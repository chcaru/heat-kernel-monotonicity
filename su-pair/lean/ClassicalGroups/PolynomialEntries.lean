/-
The same determinant expansion in the modular and real coefficient rings.
-/
import ClassicalGroups.SpinIndices

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

variable {R : Type} [CommRing R]

def slotEval (x : R) (q r : ℕ) (k : ℤ) :=
  ∑ i : Fin 17, (atom q r k i.val:R)*x^(q-i.val)

def jetEval (x : R) (v : Spin m) (h : ℕ) :=
  Matrix.of fun i j : Fin (m+1) => slotEval x (height h j) i.val (site v j)

theorem slot_eval (x : R) (hq : q ≤ 16) (r : ℕ) (k : ℤ) :
    slotEval x q r k = ∑ i ∈ range (q+1), (entry q r k i:R)*x^(q-i) := by
  rw [slotEval,Fin.sum_univ_eq_sum_range (fun i => (atom q r k i:R)*x^(q-i))]
  rw [← sum_subset (s₁ := range (q+1)) (range_mono (by omega : q+1 ≤ 17)) (by
    intro i _ hi
    simp [atom,show ¬ i ≤ q by simp at hi;omega])]
  refine sum_congr rfl fun i hi => ?_
  rw [atom,if_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem jet_eval (x : R) (h : ℕ) (v : Spin m) :
    (jetEval x v h).det = ∑ σ : Equiv.Perm (Fin (m+1)), ∑ l : Choice m,
      (coeff h (v,σ,l):R)*x^degreeOf h l := by
  rw [Matrix.det_apply]
  refine sum_congr rfl fun σ _ => ?_
  simp only [jetEval,Matrix.of_apply,slotEval]
  rw [Fintype.prod_sum]
  simp only [smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,Units.smul_def,zsmul_eq_mul]
  simp only [coeff,Int.cast_mul,factor,Int.cast_prod,degreeOf]
  ring
end
end HeatKernel.FirstFoot.CentralCheck
