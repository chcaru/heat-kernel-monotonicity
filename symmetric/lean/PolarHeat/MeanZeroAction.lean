/-
On centred data the constant part of the positive kernel drops out, giving a uniform contraction.
-/
import PolarHeat.ClassicalMixing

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

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem contract (ht : 0 < t) (hb : ∀ x y, B ≤ K t x y)
    (hg : Continuous g) (hh : (∫ x, g x ∂μ) = 0) (hc : ∀ x, |g x| ≤ C) (x : X) :
    |action μ K g t x| ≤ (1-B) * C := by
  haveI := k.volume.1
  have h := k.row ht x
  have hs := h.sub (continuous_const (y := B))
  have he : action μ K g t x = ∫ y, (K t x y-B) * g y ∂μ := by
    simp only [action,if_neg ht.ne',sub_mul]
    rw [integral_sub (f := fun y => K t x y * g y) (g := fun y => B * g y) (Walk.int (h.mul hg) μ)
      (Walk.int (continuous_const.mul hg) μ),integral_const_mul,hh,mul_zero,sub_zero]
  rw [he]
  refine abs_integral_le_integral_abs.trans (le_trans (integral_mono
    (Walk.int (hs.mul hg).abs μ) (Walk.int (hs.mul (continuous_const (y := C))) μ) ?_) ?_)
  · intro z
    simp only [Pi.mul_apply,Pi.sub_apply]
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (hb _ _))]
    exact mul_le_mul_of_nonneg_left (hc z) (sub_nonneg.mpr (hb _ _))
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [integral_mul_const,integral_sub (Walk.int h μ) (integrable_const _),k.unit ht]
  simp

end HeatKernel
end
end PolarHeat.Riemann
