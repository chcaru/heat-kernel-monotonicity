/-
Integrate the differentiated convolution with respect to normalized volume.
-/
import PolarHeat.EndpointConvolution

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

set_option maxHeartbeats 500000 in
theorem integrated (hr : 0 < r) (hs : 0 < s) (e : r+s = t) (a : X)
    (h : ∀ z, |K r a z * (2*t*k.velocity c s z + B*K s z (c 0))| ≤
        ε * (K r a z * K s z (c 0) + K t a (c 0))) :
    |2*t*k.velocity c t a + B*K t a (c 0)| ≤ 2*ε*K t a (c 0) := by
  haveI := k.volume.1
  have hp := k.row hr a
  have hq := k.column hs (c 0)
  have hd := (k.velocity c s).continuous
  have hu : Integrable (fun z => K r a z * k.velocity c s z) μ :=
    (hp.mul hd).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hv : Integrable (fun z => K r a z * K s z (c 0)) μ :=
    (hp.mul hq).integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have he : (∫ z, K r a z * (2*t*k.velocity c s z + B*K s z (c 0)) ∂μ) =
      2*t*k.velocity c t a + B*K t a (c 0) := by
    simp_rw [mul_add,mul_left_comm (K r a _) (2*t),mul_left_comm (K r a _) B]
    rw [integral_add (hu.const_mul _) (hv.const_mul _),integral_const_mul,integral_const_mul,
      ← k.velocity_convolution hc hr hs,← k.law hr hs,e]
  rw [← he]
  refine abs_integral_le_integral_abs.trans ((integral_mono ?_ ?_ h).trans_eq ?_)
  · exact ((hp.mul ((continuous_const.mul hd).add (continuous_const.mul hq))).abs)
      |>.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  · exact (hv.add (integrable_const _)).const_mul _
  rw [integral_const_mul,integral_add hv (integrable_const _),← k.law hr hs,e,
    integral_const,probReal_univ,one_smul]
  ring

end HeatKernel
end
end PolarHeat.Riemann
