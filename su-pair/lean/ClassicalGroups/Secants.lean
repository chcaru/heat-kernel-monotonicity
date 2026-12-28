/-
Two endpoint slopes of the normalized discrete Gaussian determinant.
-/
import ClassicalGroups.ExactTransition

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem chord_aux (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (w : ℕ → ℝ) (h : ∀ i, w i ∈ Set.Ioo (0:ℝ) 1) (k : ℕ) :
    ∏ i ∈ range k, (1-w i*u) ≤ 1-u+u*∏ i ∈ range k, (1-w i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h0 : (∏ i ∈ range k, (1-w i)) ≤ 1 :=
      prod_le_one (fun i _ => sub_nonneg.mpr (h i).2.le)
        (fun i _ => sub_le_self _ (h i).1.le)
    rw [prod_range_succ,prod_range_succ]
    have hp : 0 ≤ 1-w k*u := sub_nonneg.mpr ((mul_le_of_le_one_right (h k).1.le hu.2).trans (h k).2.le)
    refine (mul_le_mul_of_nonneg_right ih hp).trans ?_
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))
      (h k).1.le) (sub_nonneg.mpr h0)]

theorem chord (hn : 0 < n) (ht : 0 < t) (x : ℝ) :
    exp (L n t x - L n t 0) ≤ 1-P x+P x*ratio n t := by
  obtain ⟨F⟩ := factors hn ht
  have h (s : ℝ) : Tendsto (fun k => ∏ i ∈ range k, (1-F.w i*P s)) atTop
      (𝓝 (exp (L n t s - L n t 0))) := by
    simpa only [exp_sum,fun i => exp_log (unit_pos (F.in_range i) s)] using (F.limit s).rexp
  have he := h (1/2)
  rw [← ratio_log n ht,exp_log (ratio_pos n ht)] at he
  simp only [P_half,mul_one] at he
  exact le_of_tendsto_of_tendsto (h x)
    (tendsto_const_nhds.add (he.const_mul (P x))) (Eventually.of_forall fun k =>
      chord_aux _ (P_range x) F.w F.in_range k)

theorem half_chord (hn : 0 < n) (ht : 0 < t) (x : ℝ) :
    L n t (x+1/2) ≤ L n t (1/2) + (gap n t/ratio n t)*P x := by
  have h := chord hn ht (x+1/2)
  rw [P_add,show L n t (x+1/2)-L n t 0 =
    L n t (x+1/2)-L n t (1/2)+log (ratio n t) by rw [ratio_log _ ht];ring,
    exp_add,exp_log (ratio_pos n ht)] at h
  rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ (ratio_pos n ht),gap]
  linarith only [h,mul_le_mul_of_nonneg_right (add_one_le_exp (L n t (x+1/2) - L n t (1/2)))
    (ratio_pos n ht).le]


theorem secant_up (hn : 0 < n) (ht : 0 < t) :
    ratio n t*(opposite n t-1) ≤ rate n t * gap n t := by
  have hf : ContDiff ℝ ∞ (fun x => L n t (x+1/2)) :=
    (log_smooth n ht).comp (contDiff_id.add contDiff_const)
  have he := second_le hf (contDiff_const.add (contDiff_const.mul P_smooth))
    (by simp [P_zero]) (Eventually.of_forall fun x => half_chord hn ht x)
  rw [J_add contDiff_const (contDiff_const.mul P_smooth),J_mul P_smooth,circle_jets.1] at he
  simp only [J,iteratedDeriv_const,iteratedDeriv_comp_add_const,zero_add] at he
  norm_num [iteratedDeriv_succ,L_second ht] at he
  have := ratio_pos n ht
  rw [opposite,rate]
  field_simp at he ⊢
  linarith only [he]

theorem secant_down (hn : 0 < n) (ht : 0 < t) :
    rate n t*gap n t ≤ 1-fraction n t := by
  let b : Fin n := ⟨0,hn⟩
  have hh := hasSum_le (fun i => show zig n t (i+1) ≤ 2*powerPair n t (i+1) by
    rw [zig,powerPair,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pair_pos b ht _).le
    have := (sign_bound (i+1)).1
    push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) i]) (zig_sum b ht) ((powerPair_sum_zero b ht).mul_left 2)
  have := rate_pos hn ht
  apply le_of_mul_le_mul_left _ (standard_pos hn ht)
  field_simp at hh
  linarith only [hh]
end
end HeatKernel.FirstFoot.Ensemble
