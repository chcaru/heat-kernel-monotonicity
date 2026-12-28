/-
Logarithms of the normalized two-bit factors along the real circle.
-/
import ClassicalGroups.LogProduct

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem P_range (s : ℝ) : P s ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,sin_sq_le_one _⟩
theorem P_zero : P 0 = 0 := by simp [P]
theorem P_add (s : ℝ) : P (s+1/2) = 1-P s := by
  rw [P,mul_add,← mul_div_assoc,mul_one,sin_add_pi_div_two,cos_sq'];rfl
theorem P_sub (s : ℝ) : P (s-1/2) = 1-P s := by
  rw [P,mul_sub,← mul_div_assoc,mul_one,sin_sub_pi_div_two,neg_sq,cos_sq'];rfl

theorem damp_lt {a : ℝ} (h : a ∈ Set.Ioo (0:ℝ) 1) : damp a ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := h
  unfold damp
  exact ⟨by positivity,by rw [div_lt_one (by positivity)]; nlinarith [sq_pos_of_neg (sub_neg.mpr hb)]⟩

theorem unit_pos {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (s : ℝ) : 0 < 1-a*P s :=
  sub_pos.mpr (lt_of_le_of_lt (mul_le_of_le_one_right ha.1.le (P_range s).2) ha.2)

theorem phase_product (hn : 0 < n) (ht : 0 < t) (s : ℝ) :
    G n t (phase s) / G n t 1 = ((H n t s / H n t 0:ℝ):ℂ) := by
  have he : G n t 1 = E n 0 t 0 := by simp [G]
  rw [phase,he,pullback hn ht,E_eq _ ht,← Complex.ofReal_zero,E_eq _ ht,
    ← Complex.ofReal_div,mul_div_mul_left]
  have h := Weyl.factorials_pos n
  unfold normalization
  positivity

structure Factors (n : ℕ) (t : ℝ) where
  w : ℕ → ℝ
  in_range : ∀ i, w i ∈ Set.Ioo (0:ℝ) 1
  sum : Summable w
  limit : ∀ s, Tendsto (fun m => ∑ i ∈ range m, log (1-w i*P s))
    atTop (𝓝 (L n t s - L n t 0))

theorem factors (hn : 0 < n) (ht : 0 < t) : Nonempty (Factors n t) := by
  obtain ⟨R⟩ := exists_row hn (show 0 < π^2/t by positivity)
  let w := fun i => damp (R.α i)
  have hw i : w i ∈ Set.Ioo (0:ℝ) 1 := damp_lt (R.alpha_range i)
  refine ⟨w,hw,?_,?_⟩
  · refine (R.alpha_sum.mul_left 4).of_nonneg_of_le (fun i => (hw i).1.le) fun i => ?_
    have h := (R.alpha_range i).1
    exact div_le_self (by positivity) (by nlinarith)
  intro s
  have he := (product_formula R ht rfl (show phase s ≠ 0 from Complex.exp_ne_zero _)).tendsto_prod_nat
  rw [phase_product hn ht] at he
  have hg : Tendsto (fun m => ∏ i ∈ range m, (1-w i*P s)) atTop (𝓝 (H n t s / H n t 0)) := by
    have hr := (Complex.continuous_re.tendsto _).comp he
    refine (show Tendsto _ atTop (𝓝 (H n t s / H n t 0)) from hr).congr' ?_
    filter_upwards with m
    simp only [Function.comp_apply,phase_pair s _ (R.alpha_range _).1,← Complex.ofReal_prod,
      Complex.ofReal_re,w]
  rw [L,L,← Real.log_div (H_pos n ht _).ne' (H_pos n ht _).ne']
  refine (hg.log (div_pos (H_pos n ht _) (H_pos n ht _)).ne').congr' ?_
  filter_upwards with m
  exact Real.log_prod fun i _ => (unit_pos (hw i) s).ne'
end
end HeatKernel.FirstFoot.Ensemble
