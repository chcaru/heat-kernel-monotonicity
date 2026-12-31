/-
A nonnegative unit mass smooth approximation of the point, eventually supported in each neighborhood.
-/
import PolarHeat.BumpNormalization

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable (s : Symmetric E X) {x y z : X} {ε r t : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)

namespace Seed

omit [BorelSpace X] in
lemma continuous (μ : Measure X) (x : X) (r : ℝ) : Continuous (shape μ x r) :=
  (profile_cont r).div_const _

include k

lemma mono [CompactSpace X] (x : X) (r : ℝ) : AntitoneOn (shape μ x r) (Set.Ici 0) :=
  fun _ ha _ hb h => div_le_div_of_nonneg_right (profile_mono r ha hb h) (positive k x r).le

lemma nonneg [CompactSpace X] (x : X) (r : ℝ) (y : X) : 0 ≤ data μ x r y :=
  div_nonneg (Real.smoothTransition.nonneg _) (positive k x r).le

omit k [BorelSpace X] in
lemma vanishes (hr : 0 < r) (hy : r ≤ dist x y) : data μ x r y = 0 := by
  change profile r (dist x y) / _ = 0
  rw [profile_zero hr hy,zero_div]

omit k [BorelSpace X] in
lemma support (hr : 0 < r) : tsupport (data μ x r) ⊆ closedBall x r := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  rw [mem_closedBall,dist_comm]
  exact le_of_not_ge fun h => hy (vanishes hr h)

omit k [BorelSpace X] in
include s in
theorem smooth (x : X) : ∀ᶠ r in 𝓝[>] (0:ℝ),
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (data μ x r) := by
  obtain ⟨δ,hδ,h⟩ := s.small_data x
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr using (h _ hr.1 hr.2).div_const _

end Seed
end
end PolarHeat.Riemann
