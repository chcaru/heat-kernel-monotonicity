/-
Quantitative inputs to the midpoint argument. The small ball,
off-cut and derivative conditions are on each regular half. The
full endpoint may be conjugate.
-/
import PolarHeat.BridgeTail

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Bridge
noncomputable section

open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

variable [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ]
    {k : ℝ → X → X → ℝ} {a : X} {c : ℝ → X} {σ : ℝ → ℝ} {t : ℝ}

open Metric

structure LocalBounds (μ : Measure X) (k : ℝ → X → X → ℝ) (σ : ℝ → ℝ) (a x : X) : Prop where
  size : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ t ∧ |σ t| ≤ 1
  estimates : ∃ A C U : ℝ, 0 < A ∧ 0 ≤ C ∧ 0 < U ∧
    ∀ b ∈ midpoints a x,
      (∀ᶠ y in 𝓝 b, gap a x y ≤ C * dist y b ^ 2) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), U * σ t ≤ μ.real (ball b (sqrt t))) ∧
      (∀ᶠ p : ℝ × X in 𝓝[>] 0 ×ˢ 𝓝 b,
        A ≤ σ p.1 * exp (dist a p.2 ^ 2 / (2*p.1)) * k (p.1/2) a p.2 ∧
        A ≤ σ p.1 * exp (dist p.2 x ^ 2 / (2*p.1)) * k (p.1/2) p.2 x)

def HalfDerivative (k : ℝ → X → X → ℝ) (a : X) (c : ℝ → X) : Prop :=
  ∀ b ∈ midpoints a (c 0), ∃ e, HasDerivAt (fun s => dist b (c s) ^ 2) e 0 ∧
    Tendsto (fun p : ℝ × X => (2*p.1 * velocity k c (p.1/2) p.2) / k (p.1/2) p.2 (c 0))
      (𝓝[>] 0 ×ˢ 𝓝 b) (𝓝 (-e))

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma small_balls {b : X} {P : ℝ → X → Prop}
    (h : ∀ᶠ p : ℝ × X in 𝓝[>] 0 ×ˢ 𝓝 b, P p.1 p.2) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ ball b (sqrt t), P t y := by
  obtain ⟨p,hp,q,hq,hh⟩ := eventually_prod_iff.mp h
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp hq
  have ht : Tendsto sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! continuous_sqrt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))
  filter_upwards [hp,ht.eventually (gt_mem_nhds hδ)] with t ht' hl y hy
  exact hh ht' (he ((mem_ball.mp hy).trans hl))

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma midpoint_lower {A C : ℝ} {x y : X} (ht : 0 < t) (hσ : 0 < σ t) (ha : 0 < A)
    (h1 : A ≤ σ t * exp (dist a y ^ 2 / (2*t)) * k (t/2) a y)
    (h2 : A ≤ σ t * exp (dist y x ^ 2 / (2*t)) * k (t/2) y x)
    (hg : gap a x y ≤ C * t) :
    A^2 * exp (-C/2) / σ t ≤ mass k σ a x t y := by
  have hh : exp (-C/2) ≤ exp (-(gap a x y) / (2*t)) := by
    rw [exp_le_exp,le_div_iff₀ (by positivity)]
    linarith
  rw [div_le_iff₀ hσ]
  have he := mul_le_mul (mul_le_mul h1 h2 ha.le (ha.le.trans h1)) hh (exp_pos _).le
    (mul_nonneg (ha.le.trans h1) (ha.le.trans h2))
  rw [sq]
  refine he.trans (le_of_eq ?_)
  rw [mass,scale,gap,show energy a x / (2*t) =
    dist a y ^ 2 / (2*t) + dist y x ^ 2 / (2*t) +
      -(dist a y ^ 2 + dist y x ^ 2 - energy a x) / (2*t) by ring,exp_add,exp_add]
  ring
end
end PolarHeat.Bridge
