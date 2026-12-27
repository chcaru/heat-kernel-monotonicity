/-
Analytic group structure in the very same atlas as the metric.
Transfer analytic estimates in one variable to both positions.
-/
import AnalyticMix.Change
import MetricHeat.Group

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n}

theorem inclusion (h : Axes X) :
    letI := h.atlasData
    ContMDiff 𝓘(ℝ,Params d) 𝓘(ℝ,Mat n) ω (fun g : SU n => g.val) :=
  h.contMDiff_iff.mpr fun g => (real_patch h g 0).contDiffAt

theorem group_map (h : Axes X) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] (f : M → SU n) :
    letI := h.atlasData
    ContMDiff I 𝓘(ℝ,Mat n) ω (fun y => (f y).val) →
    ContMDiff I 𝓘(ℝ,Params d) ω f := by
  letI := h.atlasData
  intro hf x
  rw [contMDiffAt_iff_target]
  have hc : Continuous f := continuous_induced_rng.mpr hf.continuous
  refine ⟨hc.continuousAt,?_⟩
  have hz := (coord_analytic X (f x)).contMDiffAt.comp x (f := fun y => (f y).val) (hf x)
  exact hz

theorem analytic_group (h : Axes X) :
    letI := h.atlasData
    LieGroup 𝓘(ℝ,Params d) ω (SU n) := by
  letI := h.atlasData
  refine { toContMDiffMul := { toIsManifold := analytic_manifold h,contMDiff_mul := ?_ },
           contMDiff_inv := ?_ }
  · apply group_map h
    letI : ContMDiffMul 𝓘(ℝ,Mat n) ω (Mat n) := by
      constructor
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact contMDiff_iff_contDiff.mpr (contDiff_fst.mul contDiff_snd)
    exact ((inclusion h).comp contMDiff_fst).mul ((inclusion h).comp contMDiff_snd)
  apply group_map h
  have hs : ContMDiff 𝓘(ℝ,Mat n) 𝓘(ℝ,Mat n) ω star :=
    contMDiff_iff_contDiff.mpr (starL' ℝ : Mat n ≃L[ℝ] Mat n).contDiff
  exact hs.comp (inclusion h)


theorem in_coordinates (h : Axes X) {f : SU n → ℝ} :
    letI := h.atlasData
    ContMDiffAt 𝓘(ℝ,Params d) 𝓘(ℝ,ℝ) ω f g ↔
      AnalyticAt ℝ (fun x => f (h.patch g x)) 0 := by
  letI := h.atlasData
  rw [contMDiffAt_iff_source,modelWithCornersSelf_coe,Set.range_id,
    contMDiffWithinAt_univ,contMDiffAt_iff_contDiffAt]
  change ContDiffAt ℝ ω (fun x => f (h.patch g x)) (localCoord X g g.val) ↔ _
  rw [localCoord_center]
  exact ⟨fun hf => hf.analyticAt,fun hf => hf.contDiffAt⟩

theorem translated (h : Axes X) {f : SU n → ℝ}
    (hf : ∀ x, x ≠ 1 → AnalyticAt ℝ (fun z => f (h.patch x z)) 0)
    {a b : SU n} (hab : a ≠ b) :
    letI := h.atlasData
    ContMDiffAt (𝓘(ℝ,Params d).prod 𝓘(ℝ,Params d)) 𝓘(ℝ,ℝ) ω
      (fun p : SU n × SU n => f (p.1⁻¹*p.2)) (a,b) := by
  letI := h.atlasData
  letI := analytic_group h
  have ht : ContMDiff (𝓘(ℝ,Params d).prod 𝓘(ℝ,Params d)) 𝓘(ℝ,Params d) ω
      (fun p : SU n × SU n => p.1⁻¹*p.2) := contMDiff_fst.inv.mul contMDiff_snd
  exact ((in_coordinates h).mpr (hf (a⁻¹*b) (inv_mul_eq_one.not.mpr hab))).comp (a,b)
    (f := fun p : SU n × SU n => p.1⁻¹*p.2) (ht _)

end
end HeatKernel.FirstFoot.AnalyticMix
