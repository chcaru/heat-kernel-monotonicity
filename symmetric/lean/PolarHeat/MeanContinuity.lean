/-
Continuity of counting averages, including time and the initial boundary.
-/
import PolarHeat.LocalSheets

open Filter Metric Bundle
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

namespace Fibre
variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {p : X → Y} {y : Y}
    [CompactSpace X] (c : LocalCover p)

theorem continuous_mean {g : X → ℝ} (hg : Continuous g) : Continuous (mean c g) := by
  rw [continuous_iff_continuousAt]
  intro y
  letI := count c y
  obtain ⟨q,hq,_,h⟩ := local_sheets c y
  have hh : ContinuousAt (fun z => (Fintype.card (p ⁻¹' {y}) : ℝ)⁻¹ *
      ∑ i, g (q i z)) y :=
    continuousAt_const.mul (tendsto_finsetSum (f := fun i z => g (q i z)) _ fun i _ => hg.continuousAt.comp (hq i))
  exact hh.congr (h.mono fun z hz => (hz g).symm)

theorem continuous_flow {U : ℝ → X → ℝ}
    (hu : ContinuousOn (Function.uncurry U) (Set.Ici (0:ℝ) ×ˢ Set.univ)) :
    ContinuousOn (Function.uncurry (fun t => mean c (U t))) (Set.Ici (0:ℝ) ×ˢ Set.univ) := by
  intro w hw
  letI := count c w.2
  obtain ⟨q,hq,_,h⟩ := local_sheets c w.2
  have hh : ContinuousWithinAt (fun z : ℝ × Y => (Fintype.card (p ⁻¹' {w.2}) : ℝ)⁻¹ *
      ∑ i, U z.1 (q i z.2)) (Set.Ici (0:ℝ) ×ˢ Set.univ) w := by
    refine continuousWithinAt_const.mul (tendsto_finsetSum (f := fun i (z : ℝ × Y) => U z.1 (q i z.2)) _ fun i _ => ?_)
    exact (hu (w.1,q i w.2) ⟨hw.1,Set.mem_univ _⟩).comp (f := fun z : ℝ × Y => (z.1,q i z.2))
      (x := w) (s := Set.Ici (0:ℝ) ×ˢ Set.univ)
      (continuousAt_fst.prodMk ((hq i).comp continuousAt_snd)).continuousWithinAt
      (fun _ hz => ⟨hz.1,Set.mem_univ _⟩)
  apply hh.congr_of_eventuallyEq_of_mem _ hw
  filter_upwards [((continuousAt_snd (p := w)).eventually h).filter_mono
    nhdsWithin_le_nhds] with z hz using hz _

end Fibre
end
end PolarHeat.Riemann
