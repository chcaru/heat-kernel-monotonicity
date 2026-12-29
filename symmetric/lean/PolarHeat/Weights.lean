/-
Concentrating positive weights. Large sheets need not converge
after division by one another. Only their conditional observables
need to have the same limit.
-/
import PolarHeat.Rigidity
import Mathlib.Tactic.FieldSimp

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section



variable {ι : Type*} [Fintype ι] {α : Type*} {l : Filter α}
    {a b : ι → α → ℝ} {d : ℝ}

theorem concentrated_ratio (i₀ : ι) (hp : ∀ᶠ t in l, ∀ i, 0 < a i t)
    (hu : Tendsto (a i₀) l atTop)
    (h : ∀ i, Tendsto (fun t => b i t / a i t) l (𝓝 d) ∨
      ∃ e, Tendsto (fun t => b i t - d * a i t) l (𝓝 e)) :
    Tendsto (fun t => (∑ i, b i t) / (∑ i, a i t)) l (𝓝 d) := by
  classical
  let A := fun t => ∑ i, a i t
  have hb (t : α) (ht : ∀ i, 0 < a i t) (i) : a i t ≤ A t :=
    single_le_sum (f := fun j => a j t) (fun j _ => (ht j).le) (mem_univ i)
  have ha : Tendsto A l atTop := by
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [hu.eventually (eventually_ge_atTop r), hp] with t ht ht'
    exact ht.trans (hb t ht' i₀)
  have he (i) : Tendsto (fun t => (b i t - d * a i t) / A t) l (𝓝 0) := by
    rcases h i with h1 | ⟨e,h1⟩
    · apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      have h0 : Tendsto (fun t => |b i t / a i t - d|) l (𝓝 0) := by
        simpa using! (h1.sub_const d).abs
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ h0
      filter_upwards [hp] with t ht
      have hle := hb t ht i
      have hA := (ht i).trans_le hle
      rw [Function.comp_apply, show b i t / a i t - d = (b i t - d * a i t) / a i t by
        rw [sub_div, mul_div_cancel_right₀ _ (ht i).ne'], abs_div, abs_div,
        abs_of_pos hA, abs_of_pos (ht i)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (ht i) hle
    exact h1.div_atTop ha
  have hx := (tendsto_finsetSum univ fun i _ => he i).add_const d
  rw [sum_const_zero, zero_add] at hx
  refine hx.congr' ?_
  filter_upwards [hp] with t ht
  rw [← sum_div, sum_sub_distrib, ← mul_sum]
  change ((∑ i, b i t) - d * A t) / A t + d = (∑ i, b i t) / A t
  rw [sub_div, mul_div_cancel_right₀ _ ((ht i₀).trans_le (hb t ht i₀)).ne', sub_add_cancel]
end
end PolarHeat
