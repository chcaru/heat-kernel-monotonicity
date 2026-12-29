/-
Every non-minimizing neighborhood has vanishing normalized mass
and signed scaled derivative, locally uniformly as time tends to zero.
-/
import PolarHeat.HeatUpper

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X]

variable {k : ℝ → X → X → ℝ} {a x b : X} {c : ℝ → X} {σ : ℝ → ℝ}

lemma half_time : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨by
    simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.div_const (2:ℝ) : Continuous (fun t : ℝ => t/2)).tendsto 0)
        (s := Set.Ioi 0)), by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact half_pos (show 0 < t from ht)⟩

lemma half_product (h : Upper k c) (hn : b ∉ midpoints a x)
    (hσ : ∀ᶠ t in 𝓝[>] (0:ℝ), |σ t| ≤ 1) {f : ℝ → X → ℝ}
    (hf : ∀ ε, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y,
      |f t y| ≤ exp ((ε - dist y x ^ 2)/(4*t))) :
    Tendsto (fun p : ℝ × X => scale σ (energy a x) p.1 *
      (k (p.1/2) a p.2 * f (p.1/2) p.2)) (𝓝[>] 0 ×ˢ 𝓝 b) (𝓝 0) := by
  let δ := gap a x b / 4
  have hd : 0 < δ := div_pos (gap_pos hn) (by norm_num)
  have hδ : 3 * δ < gap a x b := by unfold δ; linarith [gap_pos hn]
  have hc : Continuous (gap a x) := by unfold gap; fun_prop
  have ht : Tendsto Prod.fst (𝓝[>] (0:ℝ) ×ˢ 𝓝 b) (𝓝[>] 0) := tendsto_fst
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    ((exponential_decay hd).comp ht)
  filter_upwards [ht.eventually hσ, ht.eventually self_mem_nhdsWithin,
    (half_time.comp ht).eventually (h.heat _ hd), (half_time.comp ht).eventually (hf _ hd),
    tendsto_snd.eventually (hc.continuousAt.eventually (lt_mem_nhds hδ))]
    with p hp ht' h1 h2 h3
  simp only [Function.comp_apply,scale,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul (mul_le_of_le_one_left (exp_pos _).le hp)
    (mul_le_mul (h1 a p.2) (h2 p.2) (abs_nonneg _) (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add,exp_le_exp]
  have hz : 0 < p.1 := ht'
  change 3 * δ < gap a x p.2 at h3
  unfold gap at h3
  simp only [Function.comp_apply]
  field_simp
  linarith

lemma Upper.tail (h : Upper k c) (hn : b ∉ midpoints a (c 0))
    (hσ : ∀ᶠ t in 𝓝[>] (0:ℝ), |σ t| ≤ 1) :
    Tendsto (fun p : ℝ × X => mass k σ a (c 0) p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 b) (𝓝 0) ∧
    Tendsto (fun p : ℝ × X => flux k σ a c p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 b) (𝓝 0) := by
  refine ⟨half_product (f := fun t y => k t y (c 0)) h hn hσ
    (fun ε hε => (h.heat _ hε).mono fun _ ht _ => ht _ _), ?_⟩
  refine (half_product (f := fun t y => 4*t * velocity k c t y)
    h hn hσ h.gradient).congr' (Eventually.of_forall fun p => ?_)
  change _ = flux k σ a c p.1 p.2
  rw [flux, show 4*(p.1/2) = 2*p.1 by ring]
end
end PolarHeat.Bridge
