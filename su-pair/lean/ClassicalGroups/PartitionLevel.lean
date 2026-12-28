/-
Partitions in shifted coordinates. Their weights use the squared Weyl dimension.
-/
import Mathlib.Data.Pi.Interval
import ClassicalGroups.MiddleInterval

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem permute (m : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) :
    size (m ∘ σ) ^ 2 = size m ^ 2 := by
  have e : vandermonde (m ∘ σ) = ((Equiv.Perm.sign σ : ℤ):ℂ) * vandermonde m :=
    Matrix.det_permute' σ (Matrix.of fun i j => (m j:ℂ) ^ Wronskians.consecutive n i)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,Complex.ofReal_pow,dimension_real,dimension_real,dimension,dimension,e]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [neg_div,neg_sq]

theorem base_size (n : ℕ) : size (base n)^2 = 1 := by
  rw [base_rev,permute,size,dimension_trivial]
  simp

theorem strict_diff (hm : StrictMono m) : Monotone (m - base n) := by
  cases n with
  | zero => intro i;exact Fin.elim0 i
  | succ n =>
    refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    have h := Fin.strictMono_iff_lt_succ.mp hm i
    simp only [Pi.sub_apply,base,Fin.val_succ,Fin.val_castSucc]
    omega

def InLevel (d : ℕ) (m : Fin n → ℤ) :=
  StrictMono m ∧ 0 ≤ m ∧ ∑ i, m i = (Weyl.degree n:ℤ) + d

variable {d : ℕ}

theorem base_level (n : ℕ) : InLevel 0 (base n) := by
  refine ⟨fun i j h => by simp only [base]; omega,fun i => by simp [base],?_⟩
  simp [base_total]

theorem level_zero (h : InLevel 0 m) : m = base n := by
  cases n with
  | zero => funext i;exact Fin.elim0 i
  | succ n =>
    have he : ∀ i, base (n+1) i ≤ m i := by
      intro i
      have hh := strict_diff h.1 (show (0:Fin (n+1)) ≤ i from Fin.zero_le _)
      simp [base] at hh ⊢
      have hi : 0 ≤ m 0 := h.2.1 0
      omega
    exact funext fun i => ((Finset.sum_eq_sum_iff_of_le (s := univ)
      (fun j _ => he j)).mp (by rw [base_total,h.2.2];simp) i (mem_univ i)).symm

theorem finite_support (n d : ℕ) : {m : Fin n → ℤ | InLevel d m}.Finite := by
  refine (Set.finite_Icc (0:Fin n → ℤ) (fun _ => (Weyl.degree n:ℤ) + d)).subset ?_
  intro m hm
  refine ⟨hm.2.1,fun i => ?_⟩
  have hi := single_le_sum (f := m) (fun j _ => hm.2.1 j) (mem_univ i)
  rwa [hm.2.2] at hi
end
end HeatKernel.FirstFoot.LateTime
