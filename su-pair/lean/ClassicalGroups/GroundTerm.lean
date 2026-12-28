/-
The single-lift coefficient is a trace of diagonal jets.
-/
import ClassicalGroups.Shortest

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


theorem zero_jet (i j : Fin n) (z : ℂ) :
    B (consecutive n j) (consecutive n i) 0 z = (1:Matrix (Fin n) (Fin n) ℂ) i j := by
  simp only [B_zero,index_inj.eq_iff,Matrix.one_apply]

theorem vacuum_atom (n : ℕ) (z : ℂ) : atom (vacuum n) z = 1 := by
  have he : jets (vacuum n).val z = 1 := by
    ext i j : 1
    simpa [jets,vacuum] using zero_jet i j z
  rw [atom,he]
  simp [cost,vacuum]

theorem det_one_col (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (h : ∀ i k, k ≠ j → A i k = (1:Matrix (Fin n) (Fin n) ℂ) i k) :
    A.det = A j j := by
  have e := Matrix.det_updateCol_sum (1:Matrix (Fin n) (Fin n) ℂ) j (fun i => A i j)
  rw [Matrix.det_one,smul_eq_mul,mul_one] at e
  refine Eq.trans ?_ e
  congr 1
  ext i k : 1
  by_cases he : k = j
  · simp [he,Matrix.one_apply]
  simp [he,h i k he]

theorem unit_atom (j : Fin n) (z : ℂ) :
    atom (unitLift j) z = B (consecutive n j) (consecutive n j) 1 z := by
  rw [atom,priced,det_one_col _ j]
  · simp [jets,unitLift,Winding.single]
  intro i k hk
  simpa [jets,unitLift,Winding.single,hk] using zero_jet i k z

theorem trace_one (n : ℕ) (z : ℂ) :
    ∑ i : Fin n, atom (unitLift i) z = ∑ j ∈ range n, B j j 1 z := by
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp Fin.revPerm (fun i : Fin n => B i.val i.val 1 z)]
  simp only [unit_atom,index_rev,Fin.revPerm_apply]

theorem diagonal (q : ℕ) (z : ℂ) :
    B q q 1 z = ∑ l ∈ range (q+1), (q.choose l:ℂ)*(-2*z)^l / ↑l.factorial := by
  rw [B,← sum_range_reflect (fun l => (q.choose l:ℂ)*(-2*z)^l / ↑l.factorial)]
  refine sum_congr rfl fun l hl => ?_
  have h := Nat.choose_symm (show l ≤ q by simp at hl;omega)
  simp [h]


theorem stick (n l : ℕ) : ∑ q ∈ range n, q.choose l = n.choose (l+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

def laguerre (n : ℕ) (z : ℂ) :=
  ∑ l ∈ range n, (n.choose (l+1):ℂ)*(-2*z)^l / ↑l.factorial

theorem ground (n : ℕ) (z : ℂ) :
    ∑ i : Fin n, atom (unitLift i) z = laguerre n z := by
  rw [trace_one,laguerre]
  have he (q : ℕ) (hq : q ∈ range n) :
      B q q 1 z = ∑ l ∈ range n, (q.choose l:ℂ)*(-2*z)^l / ↑l.factorial := by
    rw [diagonal]
    apply sum_subset (range_mono (mem_range.mp hq))
    intro l _ hl
    simp only [mem_range] at hl
    simp [Nat.choose_eq_zero_of_lt (show q < l by omega)]
  rw [sum_congr rfl he,sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_div,← sum_mul,← Nat.cast_sum,stick]
end
end HeatKernel.FirstFoot.ShortTime
