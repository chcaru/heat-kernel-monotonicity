/-
Differentiate the bounded response relation with respect to the initial pole, including normalization.
-/
import PolarHeat.SlabVariation
import PolarHeat.SectionSmoothing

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

namespace Moving.Patch

variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}
    (b : Moving.Patch x G F Z r d χ S)

include k b

variable {M : E → ℝ} (hn : 2 * ((1:ℕ):ℝ) < -halfDim E + n)
  (hm : ∀ a ∈ S, 0 < M a ∧ Trial E (trial G F r χ n a)
      (force G F r χ n a) ∧
      Initial μ K (trial G F r χ n a) (fun t y => K t y (F a 0) * M a))
include hn hm

set_option maxHeartbeats 450000 in
theorem derivative_response (ha : a ∈ S) (v : E) (ht : 0 < t) :
    Response.Rel E t μ K (fderiv ℝ (Vary.pack (slab G F r χ n t)) a v)
      (fderiv ℝ (Vary.pack (fun p => trial G F r χ n p t)) a v -
        (M a • fderiv ℝ (k.sectionAt t ∘ (chartAt E x).symm) a v +
          fderiv ℝ M a v • k.sectionAt t ((chartAt E x).symm a))) := by
  let U := Vary.pack (fun p => trial G F r χ n p t)
  let D := Vary.pack (slab G F r χ n t)
  let J := k.sectionAt t ∘ (chartAt E x).symm
  have hu : DifferentiableAt ℝ U a :=
    (Vary.derivative (m := 0) b.domain (fun _ h z => b.trial_regular h z n 1 t) ha).differentiableAt
  have hd : DifferentiableAt ℝ D a :=
    (Vary.derivative (m := 0) b.domain (fun _ h z => b.slab_regular hn h z) ha).differentiableAt
  have hj : DifferentiableAt ℝ J a :=
    ((b.smooth_section k ht).contDiffAt (b.domain.mem_nhds ha)).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ M a :=
    ((normalize k ht (b.weighted k hn hm ht)).contDiffAt
      (b.domain.mem_nhds ha)).differentiableAt (by simp)
  have hr : ∀ᶠ p in 𝓝 a, Response.Rel E t μ K (D p) (U p - M p • J p) := by
    filter_upwards [b.domain.mem_nhds ha] with p hp
    exact b.relation k hn ht hp (hm p hp).2.1 (hm p hp).2.2
  have h := ((Response.graph k ht).derivative hr hd.hasFDerivAt).2 v
  rw [fderiv_fun_sub hu (hc.fun_smul hj),fderiv_fun_smul hc hj] at h
  simpa only [_root_.sub_apply,_root_.add_apply,_root_.smul_apply,
    ContinuousLinearMap.smulRight_apply] using! h

end Moving.Patch
end
end PolarHeat.Riemann
