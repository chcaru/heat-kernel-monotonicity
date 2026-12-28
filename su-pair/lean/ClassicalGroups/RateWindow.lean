/-
Transport reciprocal bounds from a scaled time interval to both neighbors at each distance.
-/
import ClassicalGroups.CodeBounds

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

structure Window where
  l : RatPoint
  u : RatPoint
  N : ℕ

structure Inside (W : Window) (n : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  dim : 49 ≤ n
  count : W.N ≤ n
  natural : 0 < W.N
  lower : W.l.value ≤ n*t
  upper : n*t ≤ W.u.value

theorem pi_sq_range : π^2 ∈ Set.Icc (9.869:ℝ) 9.87 := by
  constructor <;> nlinarith [pi_gt_d6,pi_lt_d6,pi_pos]

theorem neighbor_window {j i : ℕ} {W : Window} (h : Inside W n t)
    (hj : 0 < j) (h1 : j ≤ n+i) (h2 : n ≤ j+i)
    {a A : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hl : a*W.u.value*(W.N+(i:ℝ)) ≤ 9.869*W.N)
    (hu : 9.87*W.N ≤ A*W.l.value*((W.N:ℝ)-i)) (hi : i ≤ W.N) :
    a ≤ rate j t ∧ rate j t ≤ A := by
  have hN : (0:ℝ) < W.N := by exact_mod_cast h.natural
  have ht := h.pos
  have hn : (W.N:ℝ) ≤ n := by exact_mod_cast h.count
  have hh : (j:ℝ) ≤ n+(i:ℝ) := by exact_mod_cast h1
  have hh' : (n:ℝ) ≤ j+(i:ℝ) := by exact_mod_cast h2
  have hi' : (i:ℝ) ≤ W.N := by exact_mod_cast hi
  have hu1 : j*t*W.N ≤ W.u.value*(W.N+(i:ℝ)) := by
    have hr := mul_le_mul_of_nonneg_right hh hN.le
    have he := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) i)
    have hu' := mul_le_mul_of_nonneg_right h.upper (show 0 ≤ (W.N:ℝ)+i by positivity)
    linarith only [mul_le_mul_of_nonneg_right hr ht.le,mul_le_mul_of_nonneg_right he ht.le,hu']
  have hu2 : W.l.value*((W.N:ℝ)-i) ≤ j*t*W.N := by
    have hr := mul_le_mul_of_nonneg_right hh' hN.le
    have he := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α:=ℝ) i)
    have hl' := mul_le_mul_of_nonneg_right h.lower (sub_nonneg.mpr hi')
    linarith only [mul_le_mul_of_nonneg_right hr ht.le,mul_le_mul_of_nonneg_right he ht.le,hl']
  rw [rate,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · apply le_of_mul_le_mul_right _ hN
    linarith only [mul_le_mul_of_nonneg_left hu1 ha,hl,
      mul_le_mul_of_nonneg_right pi_sq_range.1 hN.le]
  apply le_of_mul_le_mul_right _ hN
  linarith only [mul_le_mul_of_nonneg_left hu2 hA,hu,
    mul_le_mul_of_nonneg_right pi_sq_range.2 hN.le]


theorem fixed_eq (n : ℕ) : (fixed n).value = n/(1000000:ℝ) := by
  rw [fixed,value_frac (by decide)];norm_num

namespace Site
variable {j i : ℕ} {W : Window} {S : Site}

def window (S : Site) (W : Window) (i : ℕ) :=
  S.check && (0:RatPoint).le S.A && decide (i ≤ W.N) &&
  (S.a*W.u*(↑W.N+↑i)).le (fixed 9869000*↑W.N) &&
  (fixed 9870000*↑W.N).le (S.A*W.l*(↑W.N-↑i))

theorem at_rate (H : S.window W i = true) (h : Inside W n t)
    (hj : 0 < j) (h1 : j ≤ n+i) (h2 : n ≤ j+i) :
    Bounds j t S.A.value S.q.value S.U.value S.D.value ∧ S.a.value ≤ rate j t := by
  simp only [window,Bool.and_eq_true,decide_eq_true_eq,le_true,value_mul,value_add,value_sub,
    lit0,value_nat] at H
  obtain ⟨⟨⟨⟨hc,hp⟩,hi⟩,hl⟩,hu⟩ := H
  have ha : 0 ≤ S.a.value := by
    simp only [check,Bool.and_eq_true] at hc
    rw [← lit0,← le_true]
    exact hc.1.1.1.1.1.1
  rw [show (fixed 9869000).value = 9.869 by rw [fixed_eq];norm_num] at hl
  rw [show (fixed 9870000).value = 9.87 by rw [fixed_eq];norm_num] at hu
  have hh := neighbor_window h hj h1 h2 ha hp hl hu hi
  exact ⟨S.bounds hc hh.1 hh.2,hh.1⟩
end Site
end
end HeatKernel.FirstFoot.Ensemble
