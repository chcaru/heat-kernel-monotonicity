/-
Scalar comparison for the contribution of all pairs to one layer.
-/
import FirstFoot.ProjectionBudget

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Motion

open BlockCost

variable {n h s : ℕ} {edge : ℕ} (m : Motion n edge) {T G : ℝ} {g : ℤ → ℝ}

/-- Uniform in the row size. The factor is three only on the first
layer of an even row. The series has finite length h - s + 1. -/
theorem scalar (ht : 0 < T) (hg : Field signedBose (m.X T) (correction g))
    (hh : 2*h+2 ≤ n ∧ n ≤ 2*h+3) (hs : 1 ≤ s) (hs' : s ≤ h)
    (hG : smallGap h (m.X T) ≤ G) :
    charge (factor n h s) (exp (-G)) *
      (∑ i ∈ range (h-s+1), m.residual T g (h-s-i)*weight (exp (-G)) i) ≤ 1 := by
  have hu := (BlockCost.trajectory m ht hg hh hs hs' hG).total
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : (2:ℝ)*h+2 ≤ n := by exact_mod_cast hh.1
  have hv : (2:ℝ)*↑(s-1:ℕ)+4+2*↑(h-s:ℕ) ≤ n := by
    rw [Nat.cast_sub hs,Nat.cast_one,Nat.cast_sub hs']
    linarith only [hn']
  have h := hu.trans hv
  simp only [mul_assoc (n:ℝ), ← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ hn
  rw [mul_one, mul_left_comm]
  exact h

end Motion

end
end HeatKernel.FirstFoot
