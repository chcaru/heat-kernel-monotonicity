/-
The kernel interchanges its endpoints on every compact Riemannian manifold.
-/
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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

theorem balance (t : ℝ) (ht : 0 < t) (x y : X) : K t x y = K t y x := by
  haveI := k.volume.1
  refine congrFun (k.test_ext (k.row ht x) (k.column ht x) ?_) y
  intro f hf
  have hc : Continuous (Function.uncurry fun y z => K t z y * f z) :=
    ((k.continuous _ ht).comp continuous_swap).mul (hf.comp continuous_snd)
  have hv : Continuous (fun y => ∫ z, K t z y * f z ∂μ) := by
    simpa only [setIntegral_univ] using! continuous_parametric_integral_of_continuous (μ := μ)
      hc isCompact_univ
  have hu : Continuous (fun y => ∫ z, K t y z * f z ∂μ) := by
    exact ((k.solves f hf).slice ht.le).congr (fun a => by simp [action,ht.ne'])
  refine congrFun (k.test_ext hu hv ?_) x
  intro g hg
  have he := (k.solves f hf).balance (k.solves g hg) k.volume ht
  simp only [action,if_neg ht.ne',if_true] at he
  rw [he]
  have hw : Continuous (Function.uncurry fun y z => K t z y * f z * g y) :=
    hc.mul (hg.comp continuous_fst)
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap_of_hasCompactSupport hw (.of_compactSpace _)]
  simp only [← integral_const_mul,mul_left_comm,mul_comm]

end HeatKernel
end
end PolarHeat.Riemann
