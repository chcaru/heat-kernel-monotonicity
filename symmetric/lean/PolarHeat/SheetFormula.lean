/-
Exact heat formula with probability volume on both spaces. The factor is the number of sheets.
-/
import PolarHeat.FiberTranslations
import PolarHeat.CoverAveraging
import PolarHeat.RadialSpectrum
import PolarHeat.SheetEstimates

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open MeasureTheory

variable {X A : Type} [MetricSpace X] [MetricSpace A] {L Q : Submodule ℤ V}
    {P : LocalFlats X L} {M : LocalFlats A Q} {T : Transvection P} {B : Transvection M}
    {p : A → X} {ι : Type} [Fintype ι] {W : ι → V}


namespace PolarCover
variable [CompactSpace X] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {k : ℝ → A → A → ℝ} {F : ℝ → X → X → ℝ}

theorem formula (c : PolarCover T B p) (tr : Transversal L Q W)
    (d : LaplaceData μ k) (hf : Canonical F) {t : ℝ} (ht : 0 < t) :
    liftedKernel k B.pole B.chart W t = fun x => (Fintype.card ι : ℝ) * onFlat T F t x := by
  haveI : Nonempty ι := (tr.complete 0 L.zero_mem).nonempty
  obtain ⟨U,cu,hu⟩ := c.translations tr
  funext x
  have he := cu.average d B.S T.S hf ht B.pole (B.chart x)
  simp only [c.pole, c.projects, hu] at he
  exact he

end PolarCover
end
end PolarHeat
