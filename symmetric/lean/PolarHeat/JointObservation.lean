/-
Express the intrinsic limit as the initial Gaussian term minus its integrated defect.
-/
import PolarHeat.ResponseContinuity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]
open Geometry Metric

namespace PointFlow
variable (P : PointFlow E X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (v : ProbabilityVolume E μ) {t : ℝ}

include v

open Moving Moving.Patch
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}
    {χ : E → ℝ} {S : Set E} {a : E} {x y : X} {n : ℕ}
    (b : Moving.Patch x G F Z r d χ S)
include b
omit [MeasurableSpace X] [BorelSpace X] [IsProbabilityMeasure μ] v in
lemma probe_formula (hn : halfDim E < n) (ht : 0 < t) (ha : a ∈ S)
    (hc : a ∈ (chartAt E x).target) (y : X) :
    reading E (P.S y t) ((chartAt E x).symm a) =
      Moving.Patch.profile G F r χ (n+1) a t y -
        P.feedback ht.le y (Vary.pack (slab G F r χ (n+1) t) a) := by
  have h₀ : 0 < -halfDim E + ((n+1:ℕ):ℝ) := by push_cast; linarith
  rw [local_value (P.good y) b (positive_eval y) hn ht ha hc]
  unfold observe feedback
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht.le] at hs
  have h : t-s ∈ Set.Icc 0 t := ⟨sub_nonneg.mpr hs.2,sub_le_self t hs.1⟩
  have hv : Moving.Patch.defect G F r χ (n+1) a (t-s) =
      (Vary.pack (slab G F r χ (n+1) t) a).curry ⟨t-s,h⟩ := b.slab_defect h₀ ha ⟨t-s,h⟩
  simp only [Evolution.sample,max_eq_left hs.1,ContinuousMap.const_apply,Set.projIcc_of_mem _ h,hv]

end PointFlow

end
end PolarHeat.Riemann.Diffusion
