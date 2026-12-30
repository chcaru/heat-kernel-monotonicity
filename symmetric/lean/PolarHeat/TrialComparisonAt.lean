/-
A pointwise version of the comparison bound with explicit interval hypotheses.
-/
import PolarHeat.ControlledResidual

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable {A B : ℝ → X → ℝ}

variable {z w : ℝ}

open Real

theorem Trial.compare_at {n : ℕ} {R : ℝ} (h : Trial E u f) (k : HeatKernel E μ K)
    (a : Initial μ K u A) (hR : 0 < R) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : ∀ s ∈ Set.Ioo 0 t, ∀ y, 0 ≤ u s y)
    (hd : ∀ s ∈ Set.Ioo 0 t, ∀ y, 2 * |f s y| ≤ s^n * u s y + exp (-R/(4*s))) (x : X) :
    |u t x - A t x| ≤ t^(n+1) * u t x + t * exp (-R/(4*t)) := by
  refine h.power a h a k ht ht' n hu ?_
  intro s hs
  have he : exp (-R/(4*s)) ≤ exp (-R/(4*t)) := by
    rw [exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hR.le (by have := hs.1; positivity)
      (by linarith [hs.2])
  refine action_abs_plus k (h.force hs.1) (h.force hs.1) ?_ (h.time hs.1) hs.2.le x
  intro y
  rw [← two_mul]
  exact (hd s hs y).trans (add_le_add le_rfl he)
end
end PolarHeat.Riemann
