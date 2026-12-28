/-
Block directions, and the derivatives seen on a slice with two eigenvalues.
-/
import ClassicalGroups.QuarticEntries

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {S : Finset (Fin n)}

def step (S : Finset (Fin n)) : E n := ∑ i ∈ S, column i

theorem step_val (S : Finset (Fin n)) (i : Fin n) :
    (step S).2 i = if i ∈ S then 1 else 0 := by
  simp [step,column,Prod.snd_sum,Finset.sum_apply,ei,Pi.single_apply,sum_ite_eq]

@[simp] theorem step_fst (S : Finset (Fin n)) : (step S).1 = 0 := by
  simp [step,column,Prod.fst_sum]

def atBlock (S : Finset (Fin n)) (s r : ℝ) := origin n s + r • step S

theorem block_val (S : Finset (Fin n)) (i : Fin n) (s r : ℝ) :
    (atBlock S s r).2 i = if i ∈ S then r else 0 := by
  simp [atBlock,origin,step_val]

theorem block_smooth (S : Finset (Fin n)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => atBlock S p.1 p.2) := by
  unfold atBlock origin;fun_prop

@[simp] theorem block_zero (S : Finset (Fin n)) (s : ℝ) :
    atBlock S s 0 = origin n s := by simp [atBlock]

@[simp] theorem origin_zero (n : ℕ) : origin n 0 = 0 := rfl

structure Cut (S : Finset (Fin n)) (i j : Fin n) : Prop where
  hi : i ∈ S
  hj : j ∉ S

theorem Cut.ne (h : Cut S i j) : i ≠ j := by
  rintro rfl;exact h.hj h.hi

theorem Cut.gap (h : Cut S i j) (s r : ℝ) : gap i j (atBlock S s r) = r := by
  simp [Branches.gap,block_val,h.hi,h.hj]

theorem Cut.rest (h : Cut S i j) (hl : l ∈ S.erase i) : Triple i j l := by
  obtain ⟨a,b⟩ := mem_erase.mp hl
  exact ⟨h.ne,fun e => h.hj (e.symm ▸ b),a.symm⟩

theorem Cut.card (h : Cut S i j) : 1 ≤ S.card ∧ S.card < n :=
  ⟨card_pos.mpr ⟨i,h.hi⟩,by
    have := card_lt_univ_of_notMem h.hj
    simpa using this⟩

theorem D_step (f : E n → ℝ) (S : Finset (Fin n)) (z : E n) :
    D (step S) f z = ∑ i ∈ S, D (column i) f z := by simp [D,step]

theorem D2_step {f : E n → ℝ} (hf : ContDiff ℝ ∞ f) (S : Finset (Fin n)) (z : E n) :
    D (step S) (D (step S) f) z = ∑ i ∈ S, ∑ j ∈ S, D (column i) (D (column j) f) z := by
  simp only [D2_eq hf,step,map_sum,_root_.sum_apply]

  exact sum_comm
end
end HeatKernel.FirstFoot.Branches
