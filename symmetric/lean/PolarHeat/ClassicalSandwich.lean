/-
Positive time on both sides separates endpoint derivatives from the time-dependent operator.
-/
import PolarHeat.ClassicalDiffusion

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t u : ℝ} {x y : X}

namespace HeatKernel
variable (k : HeatKernel E μ K)

open Representation
variable [IsProbabilityMeasure μ] {s : ℝ}
    (bal : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)

include bal

theorem propagate_signal (ht : 0 < t) (hs : 0 < s) (x : X) :
    k.operator t (k.signal s x) = k.signal (s+t) x := by
  rw [signal,signal,k.operator_apply bal ht]
  congr 1
  ext y
  rw [k.evolved ht,action,if_neg ht.ne',k.section_apply (add_pos hs ht),k.law hs ht]
  apply integral_congr_ae
  filter_upwards with z
  rw [k.section_apply hs,bal t ht y z,mul_comm]

theorem signal_pair (ht : 0 < t) (hs : 0 < s) (x y : X) :
    ⟪k.signal t x,k.signal s y⟫ = K (t+s) x y := by
  rw [signal,signal,integral_inner,k.law ht hs]
  apply integral_congr_ae
  filter_upwards with z
  rw [k.section_apply ht,k.section_apply hs,bal s hs y z]

theorem sandwich (ht : 0 < t) (hs : 0 < s) (x y : X) :
    K (s+t) x y = ⟪k.signal (s/2) x,k.operator t (k.signal (s/2) y)⟫ := by
  rw [k.propagate_signal bal ht (half_pos hs),k.signal_pair bal (half_pos hs)
    (add_pos (half_pos hs) ht),← add_assoc,add_halves]

end HeatKernel
end
end PolarHeat.Riemann
