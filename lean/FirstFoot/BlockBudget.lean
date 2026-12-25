/-
One comparison for every size and both parities.
-/
import FirstFoot.BlockTail

open Finset Real

namespace HeatKernel.FirstFoot
noncomputable section

namespace BlockCost

variable {z A B : ℝ} {S N : ℕ} {b : ℕ → ℝ}

/-- The number of earlier layers is S, the number still to come is N.
Only the first layer of an even row may use the larger factor. -/
structure Budget (z A B : ℝ) (S N : ℕ) (b : ℕ → ℝ) : Prop where
  pos : 0 < z
  lt : z < 1
  cost : 0 ≤ B
  nn : 0 ≤ A
  unit : A ≤ 1
  gap : 8*z*A ≤ (1-z)^2
  bound : ∀ i, i ≤ N → b i ≤ (S:ℝ)*A+((i:ℝ)+2)*A+1/8
  first : B^2*(1+2*z) ≤ 32*z ∨
    (S = 0 ∧ b 0 ≤ 13/8 ∧ B^2*(1+2*z) ≤ 48*z)

namespace Budget

theorem zero (H : Budget z A B S N b) :
    B*weight z 0*(b 0-S*A) ≤ 4 := by
  have h := H.bound 0 (Nat.zero_le _)
  simp only [Nat.cast_zero, zero_add] at h
  simp only [weight, if_true, mul_one]
  rcases H.first with hp|⟨hS,h₀,hp⟩
  · exact (mul_le_mul_of_nonneg_left (by linarith : b 0-S*A ≤ 2*A+1/8) H.cost).trans
      (price_zero_two H.pos H.lt H.cost hp H.unit H.gap)
  · rw [hS] at h ⊢
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add] at h ⊢
    exact price_zero_three H.pos H.lt H.cost hp h₀ h H.gap

theorem succ (H : Budget z A B S N b) (i : ℕ) (hi : i < N) :
    B*weight z (i+1)*(b (i+1)-S*A) ≤ 2 := by
  have h := H.bound (i+1) hi
  push_cast at h
  have hp : B^2*(1+2*z) ≤ 48*z := by
    rcases H.first with h'|h'
    · linarith [H.pos]
    · exact h'.2.2
  exact (mul_le_mul_of_nonneg_left
    (show b (i+1)-S*A ≤ ((i:ℝ)+3)*A+1/8 by linarith only [h])
    (mul_nonneg H.cost (weight_nonneg H.pos.le _))).trans
      (price_succ H.pos H.lt hp H.nn H.gap i)

theorem earlier (H : Budget z A B S N b) :
    (S:ℝ)*(B*A*(∑ i ∈ range (N+1), weight z i)) ≤ 2*S := by
  rcases H.first with hp|⟨hS,_⟩
  · rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (common H.pos H.lt H.cost hp H.unit H.gap _)
      (Nat.cast_nonneg _)
  · simp [hS]

theorem total (H : Budget z A B S N b) :
    B*(∑ i ∈ range (N+1), b i*weight z i) ≤ 2*S+4+2*(N:ℝ) := by
  let f := fun i : ℕ => B*weight z i*(b i-S*A)
  have h : (∑ i ∈ range (N+1), f i) ≤ (N:ℝ)*2+4 := by
    rw [sum_range_succ']
    have ha : (∑ i ∈ range N, f (i+1)) ≤ ∑ _ ∈ range N, (2:ℝ) :=
      sum_le_sum fun i hi => H.succ i (mem_range.mp hi)
    simp only [sum_const, card_range, nsmul_eq_mul] at ha
    exact add_le_add ha H.zero
  have e : B*(∑ i ∈ range (N+1), b i*weight z i) =
      (S:ℝ)*(B*A*(∑ i ∈ range (N+1), weight z i)) + ∑ i ∈ range (N+1), f i := by
    simp only [Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp only [f]
    ring
  linarith only [e, H.earlier, h]

theorem compare (H : Budget z A B S N b) {M : ℕ → ℝ}
    (hn : ∀ i, i ≤ N → 0 ≤ b i) (hm : ∀ i, i ≤ N → M i ≤ weight z i) :
    B*(∑ i ∈ range (N+1), b i*M i) ≤ 2*S+4+2*(N:ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) H.cost) H.total
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_le_mul_of_nonneg_left (hm i h) (hn i h)

end Budget

end BlockCost

end
end HeatKernel.FirstFoot
