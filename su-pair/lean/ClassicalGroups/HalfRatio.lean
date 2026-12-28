/-
Exact scale ratios at the integer and half-integer shifts.
-/
import ClassicalGroups.FrequencyTest

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def ratio (n : ℕ) (t : ℝ) := H n t (1/2)/H n t 0
def gap (n : ℕ) (t : ℝ) := 1-ratio n t
def opposite (n : ℕ) (t : ℝ) := 2*t*R n t (1/2)/n

theorem fraction_pos (hn : 0 < n) (ht : 0 < t) : 0 < fraction n t := by
  cases n with
  | zero => omega
  | succ n =>
    have := R_pos ht n 0
    unfold fraction;positivity

theorem fraction_lt (hn : 0 < n) (ht : 0 < t) :
    fraction n t < 1 ∧ fraction n t < rate n t/2 := by
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (symmetric_variance hn ht).2.2.2.2
  rw [variance_eq n ht] at h1 h2
  unfold fraction rate
  constructor
  · field_simp at h1 ⊢
    linarith
  field_simp at h2 ⊢
  linarith

theorem opposite_ge (hn : 0 < n) (ht : 0 < t) : 2 - fraction n t ≤ opposite n t := by
  have hh := shifted ht n (1/2) (.inl rfl)
  simp only [J,iteratedDeriv_succ,iteratedDeriv_zero,L_second ht] at hh
  unfold fraction opposite
  field_simp
  apply le_of_mul_le_mul_left _ ht
  linarith only [hh]

theorem ratio_pos (n : ℕ) (ht : 0 < t) : 0 < ratio n t :=
  div_pos (H_pos n ht _) (H_pos n ht _)

theorem ratio_log (n : ℕ) (ht : 0 < t) :
    log (ratio n t) = L n t (1/2) - L n t 0 :=
  log_div (H_pos _ ht _).ne' (H_pos _ ht _).ne'

theorem P_half : P (1/2) = 1 := by simpa [P_zero] using P_add 0

theorem total_jets (F : Factors n t) (ht : 0 < t) :
    J 2 (L n t) = -F.total*(2*π^2) := by
  let a := L n t 0
  let b := F.total
  let c := F.w 0 ^ 2/4
  have h := log_smooth n ht
  have hd : ∀ᶠ x in 𝓝 (0:ℝ), L n t x ≤ model a b c x :=
    Eventually.of_forall fun x => by simpa only [model,← sq] using F.upper x
  have hu : ∀ᶠ x in 𝓝 (0:ℝ), model a b (2*b) x ≤ L n t x := by
    filter_upwards [P_smooth.continuous.continuousAt.eventually
      (gt_mem_nhds (show P 0 < 1/2 by norm_num [P_zero]))] with x hx
    convert F.lower x hx.le using 1;unfold model a b;ring
  have eq (d : ℝ) : L n t 0 = model a b d 0 := by simp [a,model,P_zero]
  have ha := second_le h (model_smooth _ _ _) (eq c) hd
  have hb := second_le (model_smooth _ _ _) h (eq (2*b)).symm hu
  rw [(model_jet _ _ _).1] at ha hb
  have he := le_antisymm ha hb
  exact he

theorem factor_scale (F : Factors n t) (hn : 0 < n) (ht : 0 < t) :
    rate n t * F.total = 1-fraction n t := by
  have he := total_jets F ht
  rw [J,iteratedDeriv_succ,iteratedDeriv_one,L_second ht] at he
  rw [rate,fraction]
  field_simp;linarith only [he]

theorem ratio_le (hn : 0 < n) (ht : 0 < t) :
    ratio n t ≤ exp (-(1-fraction n t)/rate n t) := by
  obtain ⟨F⟩ := factors hn ht
  rw [← log_le_log_iff (ratio_pos _ ht) (exp_pos _),ratio_log _ ht,log_exp,
    ← factor_scale F hn ht,neg_div,mul_div_cancel_left₀ _ (rate_pos hn ht).ne']
  have he := F.upper (1/2)
  rw [P_half] at he
  nlinarith


theorem ratio_lt (hn : 0 < n) (ht : 0 < t) : ratio n t < 1 := by
  apply (ratio_le hn ht).trans_lt
  rw [exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr (fraction_lt hn ht).1)) (rate_pos hn ht)

theorem gap_range (hn : 0 < n) (ht : 0 < t) : gap n t ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (ratio_lt hn ht),sub_lt_self _ (ratio_pos _ ht)⟩

theorem gap_lower (hn : 0 < n) (ht : 0 < t) :
    1-rate n t/2 ≤ (1+rate n t/2)*gap n t := by
  have ha := rate_pos hn ht
  have hl := ratio_le hn ht
  rw [neg_div,exp_neg,inv_eq_one_div,le_div_iff₀ (exp_pos _)] at hl
  have hh := (mul_le_mul_of_nonneg_left (add_one_le_exp _) (ratio_pos n ht).le).trans hl
  rw [gap]
  field_simp at hh
  linarith only [hh,mul_lt_mul_of_pos_right (fraction_lt hn ht).2 (ratio_pos n ht)]
end
end HeatKernel.FirstFoot.Ensemble
