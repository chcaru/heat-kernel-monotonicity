/-
A short traceless logarithm bounds from below the length of every
special unitary competitor. The common phase is the midpoint of an
interval of width at most 2π containing all the chosen angles.
-/
import FirstFoot.AngleLength

open Matrix Real Finset

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {g : ℝ → Mat n} {L c : ℝ} {u : Fin n → ℝ}

def weights (u : Fin n → ℝ) (c : ℝ) := fun i => |2*π*u i-c|

theorem weights_total (hu : ∑ i, u i = 0) (c : ℝ) :
    (∑ i, weights u c i ^ 2) = cost (generator u) + n*c^2 := by
  rw [square_cost]
  calc
    _ = ∑ i, ((2*π)^2 * u i^2 + c^2 - (4*π*c) * u i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [weights,sq_abs]
      ring
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,hu,mul_zero,sub_zero]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem weighted_start (a : Fin n → ℝ) :
    angles a 1 (rotate 0 1) = 0 := by
  simp [angles,rotate,turn]

theorem phase_shift (x c : ℝ) : (turn (-c) * phase x).re = Real.cos (2*π*x-c) := by
  unfold turn phase
  rw [← Complex.exp_add,← Complex.exp_ofReal_mul_I_re]
  push_cast
  congr 2
  ring

theorem weighted_end (hw : ∀ i, |2*π*u i-c| ≤ π) :
    angles (weights u c) 1 (rotate c (point u)) = ∑ i, weights u c i ^ 2 := by
  refine sum_congr rfl fun i _ => ?_
  simp only [rotate,of_apply,point,diagonal_apply_eq,Function.comp_apply,one_mul,phase_shift]
  rw [← Real.cos_abs,Real.arccos_cos (abs_nonneg _) (hw i),sq]
  rfl

theorem cost_nonneg (u : Fin n → ℝ) : 0 ≤ cost (generator u) := by
  rw [square_cost]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem HasLength.lower (h : HasLength g L) (h0 : g 0 = 1) (h1 : g 1 = point u)
    (hu : ∑ i, u i = 0) (hw : ∀ i, |2*π*u i-c| ≤ π) :
    √(cost (generator u)) ≤ L := by
  by_contra! hs
  obtain ⟨R,hR,hr⟩ := exists_between hs
  have he := h.angle_bound hR (weights u c) c
  rw [h0,h1,weighted_start,sub_zero,weighted_end hw,weights_total hu] at he
  have hnn := cost_nonneg u
  have hrp := h.nonneg.trans_lt hR
  have ht : R^2 < cost (generator u) := by
    nlinarith only [hrp,hr,Real.sq_sqrt hnn]
  have htp : 0 < cost (generator u) + n*c^2 :=
    add_pos_of_pos_of_nonneg ((sq_nonneg R).trans_lt ht) (by positivity)
  have hsq := pow_le_pow_left₀ htp.le he 2
  rw [Real.sq_sqrt (by positivity),sq] at hsq
  exact (not_le.mpr ht) (le_of_add_le_add_right (le_of_mul_le_mul_left hsq htp))

end
end HeatKernel.FirstFoot.Turns
