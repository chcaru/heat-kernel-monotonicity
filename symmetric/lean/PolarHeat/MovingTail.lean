/-
Joint exponential decay for both halves when the starting point also varies.
-/
import PolarHeat.BridgeTail

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X]

variable {k : ℝ → X → X → ℝ} {a x b : X} {c : ℝ → X} {σ : ℝ → ℝ}

lemma moving_product (h : Upper k c) (hn : b ∉ midpoints a x)
    (hσ : ∀ᶠ t in 𝓝[>] (0:ℝ), |σ t| ≤ 1) {f : ℝ → X → ℝ}
    (hf : ∀ ε, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y,
      |f t y| ≤ exp ((ε - dist y x ^ 2)/(4*t))) :
    Tendsto (fun p : (ℝ × X) × X => scale σ (energy p.1.2 x) p.1.1 *
      (k (p.1.1/2) p.1.2 p.2 * f (p.1.1/2) p.2)) ((𝓝[>] 0 ×ˢ 𝓝 a) ×ˢ 𝓝 b) (𝓝 0) := by
  let δ := gap a x b / 4
  have hd : 0 < δ := div_pos (gap_pos hn) (by norm_num)
  have hδ : 3 * δ < gap a x b := by unfold δ; linarith [gap_pos hn]
  have hc : Continuous (fun z : X × X => gap z.1 x z.2) := by unfold gap energy; fun_prop
  let l := ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 a) ×ˢ 𝓝 b
  have ht : Tendsto (fun p : (ℝ × X) × X => p.1.1) l (𝓝[>] 0) :=
    tendsto_fst.comp tendsto_fst
  have hu : Tendsto (fun p : (ℝ × X) × X => (p.1.2,p.2)) l (𝓝 (a,b)) := by
    rw [nhds_prod_eq]
    exact (tendsto_snd.comp tendsto_fst).prodMk tendsto_snd
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    ((exponential_decay hd).comp ht)
  filter_upwards [ht.eventually hσ, ht.eventually self_mem_nhdsWithin,
    (half_time.comp ht).eventually (h.heat _ hd), (half_time.comp ht).eventually (hf _ hd),
    ((hc.tendsto (a,b)).comp hu).eventually (lt_mem_nhds hδ)]
    with p hp ht' h1 h2 h3
  simp only [Function.comp_apply,scale,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_mul (mul_le_of_le_one_left (exp_pos _).le hp)
    (mul_le_mul (h1 p.1.2 p.2) (h2 p.2) (abs_nonneg _) (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add,exp_le_exp]
  have hz : 0 < p.1.1 := ht'
  change 3 * δ < gap p.1.2 x p.2 at h3
  unfold gap at h3
  simp only [Function.comp_apply]
  field_simp
  linarith

lemma Upper.moving_tail (h : Upper k c) (hn : b ∉ midpoints a (c 0))
    (hσ : ∀ᶠ t in 𝓝[>] (0:ℝ), |σ t| ≤ 1) :
    Tendsto (fun p : (ℝ × X) × X => mass k σ p.1.2 (c 0) p.1.1 p.2) ((𝓝[>] 0 ×ˢ 𝓝 a) ×ˢ 𝓝 b) (𝓝 0) ∧
    Tendsto (fun p : (ℝ × X) × X => flux k σ p.1.2 c p.1.1 p.2) ((𝓝[>] 0 ×ˢ 𝓝 a) ×ˢ 𝓝 b) (𝓝 0) := by
  refine ⟨moving_product (f := fun t y => k t y (c 0)) h hn hσ
    (fun ε hε => (h.heat _ hε).mono fun _ ht _ => ht _ _), ?_⟩
  refine (moving_product (f := fun t y => 4*t * velocity k c t y)
    h hn hσ h.gradient).congr' (Eventually.of_forall fun p => ?_)
  change _ = flux k σ p.1.2 c p.1.1 p.2
  rw [flux, show 4*(p.1.1/2) = 2*p.1.1 by ring]
end
end PolarHeat.Bridge
