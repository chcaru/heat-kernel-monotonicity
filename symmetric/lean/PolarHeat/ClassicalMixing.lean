/-
Heat flow preserves the integral. At a fixed positive time its continuous kernel has a positive minimum.
-/
import PolarHeat.CompactPositivity
import PolarHeat.HeatPairing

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
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

namespace HeatKernel
open Real
variable {g : X → ℝ} {t B C : ℝ}
include k

theorem preserves_integral (hg : Continuous g) (ht : 0 < t) :
    (∫ x, action μ K g t x ∂μ) = ∫ x, g x ∂μ := by
  simpa only [mul_one,action,if_true,ht.ne',if_false] using
    (k.solves g hg).balance (constant 1) k.volume ht

theorem minorant (ht : 0 < t) : ∃ B : ℝ, 0 < B ∧ B < 1 ∧ ∀ x y, B ≤ K t x y := by
  haveI := k.volume.1
  haveI := nonempty_of_isProbabilityMeasure μ
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (k.continuous t ht).continuousOn
  exact ⟨min (1/2) (K t w.1 w.2),lt_min (by norm_num) (k.positive ht _ _),
    lt_of_le_of_lt (min_le_left ..) (by norm_num),
    fun x y => (min_le_right ..).trans (hw (Set.mem_univ (x,y)))⟩

end HeatKernel
end
end PolarHeat.Riemann
