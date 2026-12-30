/-
Only the regularized kernel needs a summable series to prove time rigidity and eventual sign.
-/
import PolarHeat.DiffusionCoefficients

open Filter Set
open scoped Topology

namespace PolarHeat
noncomputable section

/-- A real function on positive times which, after any positive shift,
has an absolutely convergent expansion by discrete heat frequencies. -/
def ShiftedSeries (ι : Type) (f : ℝ → ℝ) : Prop :=
  ∀ e, 0 < e → ∃ D : HeatSeries ι, ∀ t, 0 < t → D.value t = f (e+t)

namespace ShiftedSeries
variable {ι : Type} {f : ℝ → ℝ} (p : ShiftedSeries ι f)
include p

theorem analytic : AnalyticOnNhd ℝ f (Ioi 0) := by
  intro t ht
  obtain ⟨e,hp,he⟩ := exists_between (mem_Ioi.mp ht)
  obtain ⟨D,hD⟩ := p e hp
  have hd : AnalyticAt ℝ (fun s => s-e) t := analyticAt_id.sub analyticAt_const
  refine ((D.analytic (t-e) (sub_pos.mpr he)).comp (f := fun s => s-e) hd).congr ?_
  filter_upwards [lt_mem_nhds he] with s hs
  exact (hD _ (sub_pos.mpr hs)).trans (congrArg f (add_sub_cancel ..))

theorem eventual_sign (hn : ¬∀ t, 0 < t → f t = 0) :
    (∀ᶠ t in atTop, f t < 0) ∨ ∀ᶠ t in atTop, 0 < f t := by
  push Not at hn
  obtain ⟨t,ht,hn⟩ := hn
  obtain ⟨e,hp,he⟩ := exists_between ht
  obtain ⟨D,hD⟩ := p e hp
  have h : Tendsto (fun s : ℝ => s-e) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-e) tendsto_id
  have ha : ∀ᶠ s in atTop, D.value (s-e) = f s := by
    filter_upwards [eventually_gt_atTop e] with s hs
    rw [hD _ (sub_pos.mpr hs),add_sub_cancel]
  rcases D.sign with hz|hl|hr
  · have heq := hD _ (sub_pos.mpr he)
    rw [add_sub_cancel,hz _ (sub_pos.mpr he)] at heq
    exact (hn heq.symm).elim
  · left
    filter_upwards [ha,h.eventually hl] with s hs heq using hs ▸ heq
  right
  filter_upwards [ha,h.eventually hr] with s hs heq using hs ▸ heq

theorem rigidity (h : (∃ᶠ t in atTop, f t = 0) ∨
    ∃ t : ℝ, 0 < t ∧ ∃ᶠ s in 𝓝[≠] t, f s = 0) :
    ∀ t, 0 < t → f t = 0 := by
  rcases h with hl|⟨u,hu,hs⟩
  · by_contra hn
    rcases p.eventual_sign hn with h|h
    · exact hl (h.mono fun _ ht => ht.ne)
    exact hl (h.mono fun _ ht => ht.ne')
  exact fun _ ht => p.analytic.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => 0) analyticOnNhd_const isPreconnected_Ioi hu hs ht

end ShiftedSeries
end
end PolarHeat
