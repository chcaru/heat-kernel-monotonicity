/-
A uniform bound on the exterior forces in Lemma 7.1.
The telescoping majorant avoids any estimates on the zeta function.
-/
import FirstFoot.Force
import FirstFoot.Geometry

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

/-- Distances in the first period to the right of the third distinguished site. -/
structure RightDistances (n : ℕ) (p L : ℝ) (d : ℕ → ℝ) : Prop where
  degree : 4 ≤ n
  pos : 0 < L
  period : 3*L ≤ p
  first : L ≤ d 0
  second : 2*L ≤ d 1
  rest : ∀ i, i+2 < n → 3*L ≤ d (i+2)

private def tailBound (j : ℕ) : ℝ :=
  if j = 0 then 13/40 else if j = 1 then 1/40 else 2/(27*(2*(j:ℝ)-1)^2)

private theorem tailBound_nonneg (j : ℕ) : 0 ≤ tailBound j := by
  unfold tailBound
  split_ifs <;> positivity

private theorem tailBound_step (j : ℕ) (hj : 0 < j) :
    1 / (1 + 3*(j:ℝ))^3 ≤ tailBound j - tailBound (j+1) := by
  by_cases h : j = 1
  · subst j
    norm_num [tailBound]
  have hx : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  rw [tailBound, tailBound, if_neg hj.ne', if_neg h, if_neg (by omega), if_neg (by omega)]
  push_cast
  rw [show 2*((j:ℝ)+1)-1 = 2*j+1 by ring]
  calc
    _ ≤ 1/(3*(j:ℝ))^3 := by gcongr; linarith
    _ ≤ _ := by
      have h0 : 0 < 2*(j:ℝ)-1 := by linarith
      rw [div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [show (1:ℝ) ≤ j^2 by nlinarith]

variable {n : ℕ} {p L : ℝ} {d : ℕ → ℝ}

theorem RightDistances.min (h : RightDistances n p L d) (i : ℕ) (hi : i < n) : L ≤ d i := by
  obtain _ | _ | i := i
  · exact h.first
  · linarith [h.second, h.pos]
  · linarith [h.rest i hi, h.pos]

private theorem RightDistances.start (h : RightDistances n p L d) :
    ∑ i ∈ range n, force (d i) ≤ (n:ℝ) * (3/10) * force L := by
  have hn := h.degree
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  have h0 := force_anti h.pos (h.pos.trans_le h.first) h.first
  have h1 := force_scale h.pos (by norm_num : (1:ℝ) ≤ 2) h.second
  have hm : ∑ i ∈ range m, force (d (i+2)) ≤ ∑ _ ∈ range m, force L / 27 := by
    refine sum_le_sum fun i hi => ?_
    have hd := h.rest i (by have := mem_range.mp hi; omega)
    linarith only [force_scale h.pos (by norm_num : (1:ℝ) ≤ 3) hd]
  rw [sum_const, card_range, nsmul_eq_mul] at hm
  rw [sum_range_succ', sum_range_succ']
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  push_cast
  linarith only [h0, h1, hm, force_pos h.pos, mul_le_mul_of_nonneg_right hm2 (force_pos h.pos).le]

private theorem RightDistances.step (h : RightDistances n p L d) (j : ℕ) :
    ∑ i ∈ range n, force (d i + j*p) ≤
      (n:ℝ) * (tailBound j - tailBound (j+1)) * force L := by
  rcases eq_zero_or_pos j with rfl | hj
  · convert h.start using 1
    · simp
    · norm_num [tailBound]
  have h0 : 1 ≤ 1+3*(j:ℝ) := by simp
  rw [mul_assoc, show (n:ℝ) * ((tailBound j - tailBound (j+1)) * force L) =
      ∑ _ ∈ range n, (tailBound j - tailBound (j+1)) * force L by
    rw [sum_const, card_range, nsmul_eq_mul]]
  refine sum_le_sum fun i hi => ?_
  have hd : (1+3*(j:ℝ))*L ≤ d i + j*p := by
    linarith only [h.min i (mem_range.mp hi),
      mul_le_mul_of_nonneg_left h.period (show (0:ℝ) ≤ j by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tailBound_step j hj) (force_pos h.pos).le)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
  exact force_scale h.pos h0 hd

/-- All right-hand sites through any number of complete periods cost
at most 13 n f(L) / 40. This sharpens the bound used for n ≥ 5 and
still gives enough room in dimension four. -/
theorem RightDistances.bound (h : RightDistances n p L d) (m : ℕ) :
    ∑ j ∈ range m, ∑ i ∈ range n, force (d i + j*p) ≤ (n:ℝ) * (13/40) * force L := by
  refine (sum_le_sum (s := range m) fun j _ => h.step j).trans ?_
  have htel : ∑ j ∈ range m, (tailBound j - tailBound (j+1)) =
      tailBound 0 - tailBound m := by
    simpa [← sum_neg_distrib, sub_eq_add_neg, add_comm] using
      congrArg Neg.neg (sum_range_sub tailBound m)
  rw [← sum_mul, ← mul_sum, htel]
  have ht : tailBound 0 = 13/40 := by norm_num [tailBound]
  rw [ht]
  have := force_pos h.pos
  gcongr
  exact sub_le_self _ (tailBound_nonneg m)

end
end HeatKernel.FirstFoot
