/-
Continuous test functions are integrable. Strict positivity at one point suffices for periodic functions.
-/
import PolarHeat.PeriodAverage
import Mathlib.MeasureTheory.Measure.Support

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}

open MeasureTheory Module

variable [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set V} {f g : V → ℝ}
namespace Average

variable (b : Average L μ K) [IsProbabilityMeasure μ]


include b

omit [InnerProductSpace ℝ V] in
lemma integrable (h : Continuous f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := b.compact.exists_bound_of_continuousOn h.continuousOn
  exact Integrable.of_bound h.aestronglyMeasurable C (b.carries.mono hC)

lemma positive [FiniteDimensional ℝ V] (h : Continuous f) (p : Periodic L f)
    (hn : ∀ y, 0 ≤ f y) (hx : 0 < f x) : 0 < ∫ y,f y ∂μ := by
  obtain ⟨a,ha⟩ := Set.nonempty_iff_ne_empty.mpr
    (show μ.support ≠ ∅ from fun he => (IsProbabilityMeasure.ne_zero μ)
      (Measure.support_eq_empty_iff.mp he))
  let g := fun y => f (y+(x-a))
  have hc : Continuous g := h.comp (continuous_id.add continuous_const)
  have hp : ∀ᶠ y in 𝓝 a, 0 < g y :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa [g] using hx : 0 < g a))
  rw [← b.shift f h p (x-a)]
  apply lt_of_le_of_ne (integral_nonneg (f := g) (fun _ => hn _))
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg (f := g) (fun _ => hn _) (b.integrable hc)).mp he.symm
  have hpos := (Measure.mem_support_iff_forall a).mp ha _ hp
  exact hpos.ne' (measure_mono_null (fun y hy => (show 0 < g y from hy).ne') (ae_iff.mp hz))

end Average
end
end PolarHeat.Harmonic
