/-
Clear exactly the odd parts of the row factorials. All divisions are checked before use.
-/
import ClassicalGroups.ModularPivot

open Finset

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

variable {m n i j k w q r : ℕ}

def den (q : ℕ) := ([1,1,1,3,3,15,45,315,315,2835,14175,155925,
  467775,6081075,42567525,638512875,638512875] : List ℕ)[q]?.getD 1

def unit (q i : ℕ) := den q * 2^i / i.factorial

def fastAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | d+1 => fastAll p d && p d

theorem all_true {p : ℕ → Bool} : fastAll p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [fastAll]
  | succ n ih =>
    rw [fastAll,Bool.and_eq_true,ih]
    exact ⟨fun h i hi => if e : i = n then e.symm ▸ h.2 else h.1 _ (by omega),
      fun h => ⟨fun j hj => h _ (by omega),h n (by omega)⟩⟩

theorem units_valid : fastAll (fun q => decide (0 < den q) &&
    fastAll (fun i => decide (unit q i * i.factorial = den q * 2^i)) (q+1)) 17 = true :=
  by decide +kernel

theorem den_pos (hq : q ≤ 16) : 0 < den q := by
  have h := all_true.mp units_valid q (by omega)
  rw [Bool.and_eq_true] at h
  exact of_decide_eq_true h.1

def entry (q r : ℕ) (k : ℤ) (i : ℕ) : ℤ :=
  (r.choose i:ℤ) * k^(r-i) * (-k)^(q-i) * unit q (q-i)

def acc (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => acc v j + v j

theorem acc_eq (v : ℕ → ℤ) (q : ℕ) : acc v q = ∑ i ∈ range q, v i := by
  induction q with
  | zero => simp [acc]
  | succ q ih => rw [acc,ih,sum_range_succ]
end
end HeatKernel.FirstFoot.CentralCheck
