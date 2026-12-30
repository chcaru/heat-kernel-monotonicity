/-
On the interior of a time interval the forward-backward heat pairing has zero derivative.
-/
import PolarHeat.PositiveSliceBounds
import Mathlib.Analysis.Calculus.ParametricIntegral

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

variable [CompactSpace X] {U V : ℝ → X → ℝ} {a b t s C : ℝ}

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
namespace Solution
variable (h : Solution E U) (k : Solution E V) (m : ProbabilityVolume E μ)
include h k m

set_option maxHeartbeats 600000 in
theorem pair_derivative (hs : s ∈ Set.Ioo 0 t) :
    HasDerivAt (fun r => ∫ x, U r x * V (t-r) x ∂μ) 0 s := by
  haveI := m.1
  obtain ⟨δ,hδ,hd⟩ := exists_between (lt_min hs.1 (sub_pos.mpr hs.2))
  obtain ⟨B,hB⟩ := h.after_slice hδ
  obtain ⟨C,hC⟩ := k.after_slice hδ
  let F := fun r x => U r x * V (t-r) x
  let D := fun r x => V (t-r) x * laplacian E (U r) x - U r x * laplacian E (V (t-r)) x
  have hd' : Set.Ioo δ (t-δ) ∈ 𝓝 s :=
    Ioo_mem_nhds (lt_min_iff.mp hd).1 (lt_sub_comm.mp (lt_min_iff.mp hd).2)
  have hf (r) (hr : r ∈ Set.Ioo (0:ℝ) t) : Continuous (F r) :=
    (h.slice hr.1.le).mul (k.slice (sub_nonneg.mpr hr.2.le))
  have hw := h.twice _ hs.1
  have hv := k.twice _ (sub_pos.mpr hs.2)
  have hi : Continuous (D s) :=
    (hv.smooth.continuous.mul hw.continuous_laplacian).sub
      (hw.smooth.continuous.mul hv.continuous_laplacian)
  have hz : (∫ x, D s x ∂μ) = 0 := by
    unfold D
    rw [integral_sub (f := fun x => V (t-s) x * laplacian E (U s) x)
      (g := fun x => U s x * laplacian E (V (t-s)) x) (Walk.int (hv.smooth.continuous.mul hw.continuous_laplacian) μ)
      (Walk.int (hw.smooth.continuous.mul hv.continuous_laplacian) μ),
      m.green hv hw,sub_self]
  rw [← hz]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C*B + B*C) hd' ?_ (Walk.int (hf _ hs) μ)
      hi.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using (hf _ hr).aestronglyMeasurable
  · filter_upwards with x r hr
    have hu := hB r hr.1.le x
    have hv := hC (t-r) (lt_sub_comm.mp hr.2).le x
    rw [Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul hv.1 hu.2 (abs_nonneg _) ((abs_nonneg _).trans hv.1))
      (mul_le_mul hu.1 hv.2 (abs_nonneg _) ((abs_nonneg _).trans hu.1))
  filter_upwards with x r hr
  have hh := (k.equation _ (hδ.trans (lt_sub_comm.mp hr.2)) x).comp r
    ((hasDerivAt_id' r).const_sub t)
  convert (h.equation _ (hδ.trans hr.1) x).mul hh using 1
  all_goals first | rfl | (simp [D];ring)
end Solution
end
end PolarHeat.Riemann
