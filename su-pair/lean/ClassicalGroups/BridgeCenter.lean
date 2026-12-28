/-
The first central element and the explicit interval supplied by the bridge estimate.
-/
import ClassicalGroups.BridgeSlope

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


open Transitions

theorem lift_sq (b : Fin n) : sq (lift b 1) = ((n:ℝ)-1)/n := by
  have he (i : Fin n) : lift b 1 i ^ 2 = (1/(n:ℝ))^2 +
      if i = b then 1-2/(n:ℝ) else 0 := by
    by_cases hi : i = b <;> simp [hi,lift,Lattice.move]
    ring
  simp only [sq,he,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true]
  have hn := Fin.pos b
  field_simp;ring

theorem lift_alcove (hn : 0 < n) :
    Alcove (lift (⟨n-1,by omega⟩ : Fin n) 1) := by
  refine ⟨lift_sum _ _,fun i j hij => ?_⟩
  let b : Fin n := ⟨n-1,by omega⟩
  have hi : i ≠ b := by
    intro e;have he := congrArg Fin.val e;change i.val = n-1 at he;omega
  change lift b 1 i - lift b 1 j ∈ _
  by_cases hj : j = b <;> simp [lift,Lattice.move,hi,hj]

theorem center_slope (b : Fin n) (ht : 0 < t) :
    deriv (ShortTime.F b) t / ShortTime.F b t ≤
      n*((n:ℝ)^2-1)/12 - ((n:ℝ)^2-1)/(2*t) + π^2*(((n:ℝ)-1)/n)/t^2 := by
  have hn := Fin.pos b
  let i : Fin n := ⟨n-1,by omega⟩
  have he : Weyl.groupPoint b (lift i 1) = scalar b 1 := by
    have h : Weyl.groupPoint b (lift i 1) = scalar i 1 := by
      apply Subtype.ext
      change Turns.point (Weyl.chart b _) = Turns.point _
      rw [Weyl.chart_fixed b (lift_sum i 1)]
    rw [h]
    exact Subtype.ext ((scalar_eq i 1).trans (scalar_eq b 1).symm)
  have hh := bound_slope b (lift_alcove hn) ht
  rw [lift_sq,he] at hh
  exact hh

theorem negative (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t)
    (h : 12*π^2 < ((n:ℝ)+1) * ((n:ℝ)*t*(6-n*t))) :
    deriv (ShortTime.F b) t < 0 := by
  have hh := center_slope b ht
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  refine neg_of_div_neg_left (hh.trans_lt ?_) (ShortTime.value_pos b ht).le
  field_simp
  linarith only [mul_lt_mul_of_pos_left h (by linarith : (0:ℝ) < n-1)]

theorem expanded (hn : 16 ≤ n) (b : Fin n) (hl : π^2/(6*n) ≤ t)
    (hu : n*t ≤ 4.4 ∨ 49 ≤ n ∧ n*t ≤ 5.55) : deriv (ShortTime.F b) t < 0 := by
  have hr : (16:ℝ) ≤ n := by exact_mod_cast hn
  have hn' := Fin.pos b
  have hπ : π^2 < 9.87 := by nlinarith [pi_lt_d4,pi_pos]
  have ht : 0 < t := lt_of_lt_of_le (by positivity) hl
  refine negative (by omega) b ht ?_
  have hb : 1.6 ≤ n*t := by
    rw [div_le_iff₀ (by positivity)] at hl
    nlinarith [pi_gt_d2]
  rcases hu with h|⟨h,h'⟩
  · have hh : 7.04 ≤ n*t*(6-n*t) := by nlinarith
    linarith [mul_le_mul (show 17 ≤ (n:ℝ)+1 by linarith) hh (by norm_num) (by linarith)]
  have hn'' : (49:ℝ) ≤ n := by exact_mod_cast h
  have hh : 2.49 ≤ n*t*(6-n*t) := by nlinarith
  linarith [mul_le_mul (show 50 ≤ (n:ℝ)+1 by linarith) hh (by norm_num) (by linarith)]
end
end HeatKernel.FirstFoot.Bridge
