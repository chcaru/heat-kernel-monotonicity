/-
Parity and the sum-of-squares inequality separate the first Fourier coefficient from the other charges.
-/
import ClassicalGroups.MatrixSample

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

def energy (v : Fin n → ℤ) := ∑ j, v j ^ 2

theorem real_energy (v : Fin n → ℤ) : (energy v:ℝ) = cost v := by simp [energy,cost]
theorem parity (v : Fin n → ℤ) : energy v ≡ ∑ j, v j [ZMOD 2] := by
  apply Int.ModEq.sum
  intro j _
  rw [Int.ModEq,sq,Int.mul_emod]
  rcases show v j % 2 = 0 ∨ v j % 2 = 1 by omega with e|e <;> norm_num [e]

theorem charge_eq {M : ℕ} (h : 1 ≤ M) (k : ℤ) :
    (charge M k:ℤ) = M*k^2+k := by
  rw [charge,Int.toNat_of_nonneg]
  have hp : (1:ℤ) ≤ M := by exact_mod_cast h
  have hi : 0 ≤ k^2+k := by nlinarith [show k ≤ -1 ∨ 0 ≤ k by omega]
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg k)]

def unpack (v : Spin m) : Fin (m+1) → ℤ := site v ∘ Fin.revPerm

theorem address_eq {M : ℕ} (h : 1 ≤ M) (v : Spin m) :
    (address M v:ℤ) = M*energy (unpack v) + ∑ i, unpack v i := by
  rw [address,Nat.cast_sum,energy,mul_sum,← sum_add_distrib]
  simp only [charge_eq h,unpack,Function.comp_apply]
  exact (Equiv.sum_comp Fin.revPerm (fun j => (M:ℤ)*site v j^2 + site v j)).symm

theorem separate {S E M N r : ℤ} (hn : 0 ≤ N) (hu : N ≤ 13) (hm : 8 ≤ M)
    (h : N*(r+2) < (2*M-1)^2) (hs : S^2 ≤ N*E)
    (ha : M*E+S = M*r+1) (hp : E%2 = r%2) : E = r ∧ S = 1 := by
  suffices E = r by exact ⟨this,by rw [this] at ha;linarith⟩
  by_contra he
  rcases show E+2 ≤ r ∨ r+2 ≤ E by omega with hv|hv
  · have ht : 2*M-1 ≤ S := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show E ≤ r+2 by omega) hn]
  have hl : 2*M-1+8*(E-(r+2)) ≤ -S := by nlinarith
  have hr : 0 ≤ E-(r+2) := by linarith
  have hf : 0 ≤ -S-(2*M-1+8*(E-(r+2))) := by linarith
  have hz := mul_nonneg hf (show 0 ≤ -S+(2*M-1+8*(E-(r+2))) by linarith)
  nlinarith only [h,hs,hz,mul_nonneg hr (by linarith : 0 ≤ 16*(2*M-1)-N),sq_nonneg (E-(r+2))]
end
end HeatKernel.FirstFoot.CentralCheck
