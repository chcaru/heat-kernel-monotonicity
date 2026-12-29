/-
A common loss in the exponential rate is enough, for the kernel
and for the scaled endpoint derivative. The loss is chosen after
the positive distance gap is fixed.
-/
import PolarHeat.BridgeDensity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X]

variable {k : ℝ → X → X → ℝ} {a x b : X} {c : ℝ → X} {σ : ℝ → ℝ}

structure Upper (k : ℝ → X → X → ℝ) (c : ℝ → X) : Prop where
  heat : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ a b,
    |k t a b| ≤ exp ((ε - dist a b ^ 2) / (4*t))
  gradient : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ b,
    |4*t * velocity k c t b| ≤ exp ((ε - dist b (c 0) ^ 2) / (4*t))

lemma exponential_decay {e : ℝ} (he : 0 < e) :
    Tendsto (fun t : ℝ => exp (-e / (4*t))) (𝓝[>] 0) (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (div_pos he (by norm_num : (0:ℝ) < 4))))
  convert! h using 2
  rw [Function.comp_apply,Function.comp_apply]
  congr 1
  rw [div_eq_mul_inv,mul_inv]
  ring

lemma split_decay {e d : ℝ} (he : 2*e < d) (hσ : ∀ᶠ t in 𝓝[>] (0:ℝ), |σ t| ≤ 1)
    {f : ℝ → ℝ} (hf : ∀ ε, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
      |f t| ≤ exp ((ε - d)/(4*t))) :
    Tendsto (fun t => scale σ e t * f t) (𝓝[>] 0) (𝓝 0) := by
  let δ := (d-2*e)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr he)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (exponential_decay hd)
  filter_upwards [hσ,hf δ hd] with t ht hft
  rw [Function.comp_apply,scale,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul (mul_le_of_le_one_left (exp_pos _).le ht) hft (abs_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply le_of_eq
  congr 1
  unfold δ
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma Upper.far (h : Upper k c) {e : ℝ} (he : e < energy a (c 0))
    (hσ : ∀ᶠ t in 𝓝[>] (0:ℝ), |σ t| ≤ 1) :
    Tendsto (fun t => scale σ e t * k t a (c 0)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t => scale σ e t * (2*t * velocity k c t a)) (𝓝[>] 0) (𝓝 0) := by
  have he' : 2*e < dist a (c 0) ^ 2 := by unfold energy at he; linarith
  refine ⟨split_decay he' hσ (fun ε hε => (h.heat _ hε).mono fun _ ht => ht _ _),
    split_decay he' hσ ?_⟩
  intro ε hε
  filter_upwards [h.gradient ε hε] with t ht
  rw [show 2*t * velocity k c t a = (1/2) * (4*t * velocity k c t a) by ring, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans (ht a)
end
end PolarHeat.Bridge
