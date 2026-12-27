/-
Quantitative acceleration at a largest difference between two rows.
-/
import FirstFoot.CoolRow

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

def pairs (n : ℕ) := range n ×ˢ range n

def span (X Y : ℤ → ℝ) (a : ℕ × ℕ) :=
  diff X Y a.1 - diff X Y a.2

def rate (n : ℕ) (T : ℝ) := 2*stiffness T*n

variable {n : ℕ} {T : ℝ} {X Y F G : ℤ → ℝ}

theorem accel (h : Row n T X F) (k : Row n T Y G)
    {a : ℕ × ℕ} (ha : a ∈ pairs n) (he : ∀ b ∈ pairs n, span X Y b ≤ span X Y a) :
    rate n T * span X Y a ≤ span F G a := by
  obtain ⟨i,j⟩ := a
  obtain ⟨hi,hj⟩ := mem_product.mp ha
  have hp (l : ℕ) (hl : l ∈ range n) :
      2*stiffness T * span X Y (i,j) ≤
        (wrapped T force (X l-X i)-wrapped T force (Y l-Y i)) -
        (wrapped T force (X l-X j)-wrapped T force (Y l-Y j)) := by
    have hu := he (l,j) (mem_product.mpr ⟨hl,hj⟩)
    have hd := he (i,l) (mem_product.mpr ⟨hi,hl⟩)
    simp only [span] at hu hd ⊢
    have hv : diff Y X l ≤ diff Y X j := by
      unfold diff at hd ⊢
      linarith only [hd]
    have h1 := force_gap h k hi hl (by linarith only [hu])
    have h2 := force_gap k h hj hl hv
    unfold diff at h1 h2 ⊢
    linarith only [h1,h2]
  have hs := sum_le_sum hp
  simp only [sum_const, card_range, nsmul_eq_mul, sum_sub_distrib,h.arranged,k.arranged] at hs
  rw [rate,mul_comm (2*_),mul_assoc]
  exact hs

theorem of_trajectory (X : Trajectory n) (ht : 0 < T) :
    Row n T (X.X T) (X.F T) := ⟨X.row T ht,ht,X.law T ht⟩

end Cooling

end
end HeatKernel.FirstFoot
