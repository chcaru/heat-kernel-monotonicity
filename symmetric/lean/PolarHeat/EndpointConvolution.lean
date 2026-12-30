/-
Differentiate the heat-semigroup identity in the second endpoint using the uniform row derivative.
-/
import PolarHeat.SplitConcentration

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

variable {c : ℝ → X} (hc : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0)
include hc

open Gradient Real
variable {a y : X} {r C R ε B A : ℝ}

theorem velocity_apply (ht : 0 < t) (a : X) :
    HasDerivAt (fun u => K t a (c u)) (k.velocity c t a) 0 := by
  have hh := (ContinuousMap.evalCLM ℝ (M := ℝ) a).hasFDerivAt.comp_hasDerivAt 0
    (k.along hc ht)
  refine hh.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  change K t a (c u) = k.sectionAt t (c u) a
  rw [k.section_apply ht,k.balance t ht a (c u)]

theorem velocity_convolution (hr : 0 < r) (hs : 0 < s) (a : X) :
    k.velocity c (r+s) a = ∫ z, K r a z * k.velocity c s z ∂μ := by
  haveI := k.volume.1
  have h := ((innerSL ℝ (k.signal r a)).hasFDerivAt.comp_hasDerivAt 0
    ((ContinuousMap.toLp 2 μ ℝ).hasFDerivAt.comp_hasDerivAt 0 (k.along hc hs)))
  have hi : HasDerivAt (fun u => K (r+s) a (c u))
      ⟪k.signal r a,(ContinuousMap.toLp 2 μ ℝ) (k.velocity c s)⟫ 0 := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    exact (k.signal_pair k.balance hr hs a (c u)).symm
  have he := (k.velocity_apply hc (add_pos hr hs) a).unique hi
  rw [signal,integral_inner] at he
  simpa only [k.section_apply hr] using he

end HeatKernel
end
end PolarHeat.Riemann
