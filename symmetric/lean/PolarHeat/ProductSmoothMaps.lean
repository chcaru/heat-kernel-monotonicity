/-
Smooth maps to finite products in the product atlas.
-/
import PolarHeat.SmoothProductAssembly

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace ProductMetric

variable {ι : Type} [Fintype ι]
    {Y : ι → Type} [∀ i, TopologicalSpace (Y i)] {F : ι → Type}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, ChartedSpace (F i) (Y i)]
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ D H} {Z : Type} [TopologicalSpace Z] [ChartedSpace H Z]

theorem components {f : Z → (∀ i, Y i)} :
    ContMDiff I (ModelWithCorners.pi fun i => 𝓘(ℝ,F i)) ∞ f ↔
      ∀ i, ContMDiff I 𝓘(ℝ,F i) ∞ (fun z => f z i) := by
  constructor
  · intro h i z
    obtain ⟨hc,hd⟩ := contMDiffAt_iff.mp (h z)
    exact contMDiffAt_iff.mpr ⟨(continuous_apply i).continuousAt.comp hc,
      contDiffWithinAt_pi.mp hd i⟩
  · intro h z
    exact contMDiffAt_iff.mpr ⟨(continuous_pi fun i => (h i).continuous).continuousAt,
      contDiffWithinAt_pi.mpr fun i => (contMDiffAt_iff.mp (h i z)).2⟩

end ProductMetric

end
end PolarHeat.Riemann
