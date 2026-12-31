/-
At every positive time, heat flow from arbitrary continuous data is smooth as a path in the uniform norm.
-/
import PolarHeat.HeatPathRate

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

open Real
namespace HeatKernel
include k

variable {s t ε : ℝ}

theorem path_smooth (hf : Continuous f) : ContDiffOn ℝ ∞ (k.path f) (Set.Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro m
  induction m generalizing f with
  | zero => simpa using (k.path_continuous hf).mono Set.Ioi_subset_Ici_self
  | succ m ih =>
    intro t (ht : 0 < t)
    let g := action μ K f (t/2)
    have hg : Twice E g := (k.solves _ hf).twice _ (half_pos ht)
    have ha : ContDiffOn ℝ (↑(m+1)) (k.path g) (Set.Ioi 0) := by
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      exact ⟨fun r hr => (k.path_derivative hg hr).differentiableAt.differentiableWithinAt,
        fun h => by simp at h,
        (ih hg.continuous_laplacian).congr fun r hr => (k.path_derivative hg hr).deriv⟩
    have hp : t/2 < t := half_lt_self ht
    have hb := ha.contDiffAt (isOpen_Ioi.mem_nhds (sub_pos.mpr hp))
    apply ContDiffAt.contDiffWithinAt
    apply (hb.comp t (f := fun s => s - t/2)
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with s hs
    have hu := sub_pos.mpr hs
    ext x
    rw [Function.comp_apply,k.path_eq hg.smooth.continuous hu.le,k.path_eq hf
      ((half_pos ht).trans hs).le]
    unfold g
    rw [← k.action_add hu.le (half_pos ht).le hf,sub_add_cancel]

end HeatKernel

end
end PolarHeat.Riemann
