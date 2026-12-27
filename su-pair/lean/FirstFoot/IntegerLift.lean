/-
Integer lifts and the canonical representative in a full period.
-/
import FirstFoot.IntegerLawAll
import FirstFoot.SignedEnd

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SignedChange

open MeasureTheory Set Gaussian Laurent

open Edge

variable {m : ℕ} {j k : ℤ} {D T a b : ℝ}

theorem affine_shift {f : ℤ → ℝ} {c : ℝ} {n : ℤ} (hf : ∀ i, f (i+n) = f i + c) (i p : ℤ) :
    f (i + p*n) = f i + p*c := by
  induction p using Int.induction_on with
  | zero => simp
  | succ p ih =>
    rw [add_mul,one_mul,← add_assoc,hf,ih]
    push_cast
    ring
  | pred p ih =>
    have h := hf (i+(-(p:ℤ)-1)*n)
    rw [show i+(-(p:ℤ)-1)*n+n = i+(-(p:ℤ))*n by ring,ih] at h
    rw [eq_sub_of_add_eq h.symm]
    push_cast
    ring

def turn (m : ℕ) (j : ℤ) : ℤ := j / ↑(m+1:ℕ)

def residue (m : ℕ) (j : ℤ) : ℕ := (j % ↑(m+1:ℕ)).toNat

theorem residue_le (m : ℕ) (j : ℤ) : residue m j ≤ m := by
  have h := Int.emod_lt_of_pos j (show (0:ℤ) < ↑(m+1:ℕ) by omega)
  unfold residue
  omega

theorem split_label (m : ℕ) (j : ℤ) : ↑(residue m j) + turn m j*↑(m+1:ℕ) = j := by
  have h := Int.emod_nonneg j (show (↑(m+1:ℕ):ℤ) ≠ 0 by omega)
  rw [residue,Int.toNat_of_nonneg h,turn,mul_comm,Int.emod_add_mul_ediv]

theorem positive_lift (m : ℕ) (j : ℤ) :
    ∃ k : ℕ, 0 < k ∧ ∃ p : ℤ, j = k + p*↑(m+1:ℕ) := by
  refine ⟨residue m j + (m+1),by omega,turn m j - 1,?_⟩
  rw [Nat.cast_add,sub_mul,one_mul]
  linear_combination -(split_label m j)

end SignedChange

end
end HeatKernel.FirstFoot
