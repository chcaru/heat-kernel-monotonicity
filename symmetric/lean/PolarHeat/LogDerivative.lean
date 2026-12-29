/-
The scaled log derivative on a cut. All minimizing midpoints have
the same endpoint observable, by differentiable upper support.
The proof makes no assumption on a limiting bridge distribution.
-/
import PolarHeat.MassGrowth

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

variable [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]
    {k : ℝ → X → X → ℝ} {a : X} {c : ℝ → X} {σ : ℝ → ℝ} {t : ℝ}

variable {d : ℝ}

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma HalfDerivative.control (h : HalfDerivative k a c) (hu : Upper k c)
    (hk : Semigroup μ k c) (hl : LocalBounds μ k σ a (c 0))
    (hd : HasDerivAt (fun s => energy a (c s)) d 0) :
    ∀ b : X, LocalControl (𝓝[>] (0:ℝ)) (mass k σ a (c 0)) (flux k σ a c) (-d) b := by
  intro b
  by_cases hm : b ∈ midpoints a (c 0)
  · obtain ⟨e,he,ht⟩ := h b hm
    rw [endpoint hm hd he] at ht
    left
    refine ht.congr' ?_
    filter_upwards [tendsto_fst.eventually hl.size,
      tendsto_fst.eventually self_mem_nhdsWithin] with p hs hp
    exact (hk.ratio hp hs.1 a p.2).symm
  exact Or.inr (hu.tail hm (hl.size.mono fun _ ht => ht.2))

theorem log_derivative (hk : Semigroup μ k c) (hu : Upper k c)
    (hl : LocalBounds μ k σ a (c 0)) (hm : (midpoints a (c 0)).Nonempty)
    (h : HalfDerivative k a c) (hd : HasDerivAt (fun s => energy a (c s)) d 0) :
    Tendsto (fun t => (2*t * velocity k c t a) / k t a (c 0)) (𝓝[>] 0) (𝓝 (-d)) := by
  obtain ⟨b,hb,hB⟩ := hl.positive hk hm
  refine (average ?_ ?_ ?_ (h.control hu hk hl hd) hb hB).congr' ?_
  · filter_upwards [self_mem_nhdsWithin,hl.size] with t ht hs y
    exact hk.mass_pos ht hs.1 _ _ _
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hk.mass_integrable ht σ a (c 0)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hk.flux_integrable ht σ a
  · filter_upwards [self_mem_nhdsWithin,hl.size] with t ht hs
    rw [hk.integral_mass ht, hk.integral_flux ht]
    exact mul_div_mul_left _ _ (mul_pos hs.1 (exp_pos _)).ne'
end
end PolarHeat.Bridge
