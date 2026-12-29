/-
Normalized heat is bounded below at an arbitrary cut and diverges
at a cut with infinitely many minimizing midpoints.
-/
import PolarHeat.MidpointData

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

variable [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]
    {k : ℝ → X → X → ℝ} {a : X} {c : ℝ → X} {σ : ℝ → ℝ} {t : ℝ}

open Metric
variable {x : X}

omit [CompactSpace X] [BorelSpace X] [IsProbabilityMeasure μ] in
lemma LocalBounds.contribution (h : LocalBounds μ k σ a x) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∃ B : ℝ → ℝ,
      ∀ b ∈ midpoints a x, ∀ᶠ t in 𝓝[>] (0:ℝ),
        b₀ ≤ μ.real (ball b (sqrt t)) * B t ∧
        ∀ y ∈ ball b (sqrt t), B t ≤ mass k σ a x t y := by
  obtain ⟨A,C,U,hA,hC,hU,he⟩ := h.estimates
  let q := A ^ 2 * exp (-C/2)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨U*q, mul_pos hU hq, fun t => q / σ t, ?_⟩
  intro b hb
  obtain ⟨hg,hv,hl⟩ := he b hb
  have h1 := small_balls (b := b) (P := fun _ y => gap a x y ≤ C * dist y b ^ 2)
    (tendsto_snd.eventually hg)
  have h2 := small_balls (b := b) (P := fun t y =>
      A ≤ σ t * exp (dist a y ^ 2 / (2*t)) * k (t/2) a y ∧
      A ≤ σ t * exp (dist y x ^ 2 / (2*t)) * k (t/2) y x) hl
  filter_upwards [self_mem_nhdsWithin, h.size, h1, h2, hv] with t ht hs hg' hl' hv'
  refine ⟨?_, fun y hy => midpoint_lower ht hs.1 hA (hl' y hy).1 (hl' y hy).2 ?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ hs.1,mul_right_comm]
    exact mul_le_mul_of_nonneg_right hv' hq.le
  · have he' := pow_le_pow_left₀ dist_nonneg (mem_ball.mp hy).le 2
    rw [sq_sqrt (le_of_lt ht)] at he'
    exact (hg' y hy).trans (mul_le_mul_of_nonneg_left he' hC)

lemma LocalBounds.positive (h : LocalBounds μ k σ a x) (hk : Semigroup μ k c)
    (hm : (midpoints a x).Nonempty) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), b ≤ ∫ y, mass k σ a x t y ∂μ := by
  classical
  obtain ⟨b,hb,B,hB⟩ := h.contribution
  obtain ⟨z,hz⟩ := hm
  refine ⟨b,hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,h.size,hB z hz] with t ht hs he
  have hl := disjoint_sum (s := {z}) (r := sqrt t) (b := b) (B := B t)
    (hk.mass_integrable ht σ a x) (fun y => (hk.mass_pos ht hs.1 _ _ y).le)
    (by simp) (by simpa using he.1) (by simpa using he.2)
  simpa using hl

theorem LocalBounds.diverges (h : LocalBounds μ k σ a x) (hk : Semigroup μ k c)
    (hm : (midpoints a x).Infinite) :
    Tendsto (fun t => scale σ (energy a x) t * k t a x) (𝓝[>] 0) atTop := by
  obtain ⟨b,hb,B,hB⟩ := h.contribution
  have ht : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
  refine (mass_infinite hm ht hb ?_ ?_ hB).congr' ?_
  · filter_upwards [self_mem_nhdsWithin,h.size] with t ht hs y
    exact (hk.mass_pos ht hs.1 _ _ y).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hk.mass_integrable ht σ a x
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact hk.integral_mass ht σ a x
end
end PolarHeat.Bridge
