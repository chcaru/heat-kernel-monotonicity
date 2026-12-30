/-
One-sided bound on a Duhamel increment by comparison and time translation.
-/
import PolarHeat.HeatStrips
import PolarHeat.ClassicalSemigroup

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

theorem Forced.step (h : Forced E u f t) (k : HeatKernel E μ K)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (ht : s+b ≤ t) (hf : Continuous (f s))
    (he : ∀ r ∈ Set.Ioc 0 b, ∀ y, f (s+r) y ≤ action μ K (f s) r y + ε) (x : X) :
    action μ K (u (s+b)) (t-(s+b)) x ≤
      action μ K (u s) (t-s) x + b * (action μ K (f s) (t-s) x + ε) := by
  have hs' : s ≤ t := (le_add_of_nonneg_right hb).trans ht
  have F := k.solves (f s) hf
  have G := k.solves (u s) (h.slice ⟨hs,hs'⟩)
  have H := k.solves (u (s+b)) (h.slice ⟨add_nonneg hs hb,ht⟩)
  have ha := (h.interval hs ht).sub (F.linear b)
  have hz := ha.sub ((constant (X := X) (E := E) ε).linear b)
  have h₁ (y : X) : u (s+b) y - b * action μ K (f s) b y - b * ε ≤ action μ K (u s) b y :=
    hz.compare (G.forced b) (by simp [action]) (fun r hr z => by
      change f (s+r) z - action μ K (f s) r z - ε ≤ 0
      linarith [he r hr z]) hb y
  have h₂ := ((H.sub ((F.shift hb).smul b)).sub
    (constant (b * ε))).compare (G.shift hb) (by
    intro y
    simpa [action] using h₁ y) (sub_nonneg.mpr ht) x
  rw [show t-(s+b)+b = t-s by ring] at h₂
  linarith
end
end PolarHeat.Riemann
