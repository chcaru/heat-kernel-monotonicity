/-
The intrinsic heat on a finite metric quotient is the sheet average in probability volume, with an exact physical time parameter.
-/
import PolarHeat.LiftControl
import PolarHeat.LaplaceData

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open MeasureTheory Metric

variable {A X : Type} [MetricSpace A] [MetricSpace X] {p : A → X}
    {ι : Type} [Fintype ι] {U : ι → A ≃ᵢ A} {K : ℝ → A → A → ℝ}


namespace FiniteCover
variable (c : FiniteCover p U)

variable [CompactSpace A] [CompactSpace X] [Nonempty ι]
    [MeasurableSpace A] [BorelSpace A] {μ : Measure A} [IsProbabilityMeasure μ]
    (d : LaplaceData μ K) (S : Symmetries A) (T : Symmetries X)
include c S T d

theorem canonical : Canonical (c.trace K) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  haveI := d.invariant.support S c.upstairs
  haveI : IsProbabilityMeasure (μ.map p) := c.probability
  haveI : (μ.map p).IsOpenPosMeasure := c.full
  have hu := c.uniform d.invariant S T
  have k := d.canonical S c.upstairs
  have H := c.kernel k d.invariant d.kernel
  obtain ⟨a,D,B,r,h⟩ := d.estimates
  obtain ⟨C,hC,hg⟩ := h.control d.kernel
  exact hu.heat H ((c.control k h hg).error H (lt_max_of_lt_left one_pos)
    hu (c.tail k h.tail))

theorem average {F : ℝ → X → X → ℝ} (hf : Canonical F) {t : ℝ} (ht : 0 < t) (x y : A) :
    ∑ i,K t x (U i y) = (Fintype.card ι : ℝ) * F t (p x) (p y) := by
  have e := (c.canonical d S T).unique hf ht
  rw [← e,c.value (d.canonical S c.upstairs) ht,mul_inv_cancel_left₀ card_pos.ne']

end FiniteCover
end
end PolarHeat
