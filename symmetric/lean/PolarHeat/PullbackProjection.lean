/-
In matching charts the projection has identity differential. Smooth maps lift smoothly.
-/
import PolarHeat.PullbackAtlas

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

namespace Pullback

variable {Y : Type} [TopologicalSpace Y] {p : Y → X} (h : IsLocalHomeomorph p)
open Set

omit [InnerProductSpace ℝ E] in
lemma identity (y : Y) :
    (chartAt E (p y) ∘ p ∘ (patch E h y).symm) =ᶠ[𝓝 (patch E h y y)] id := by
  have hy : y ∈ (patch E h y).source := @mem_chart_source _ _ _ _ (charts E h) y
  filter_upwards [(patch E h y).open_target.mem_nhds ((patch E h y).map_source hy)] with u hu
  exact (congrFun (forward E h y) ((patch E h y).symm u)).symm.trans
    ((patch E h y).right_inv hu)

lemma smooth : letI := charts E h
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ p := by
  letI := charts E h
  intro y
  rw [contMDiffAt_iff]
  exact ⟨h.continuous.continuousAt,
    (contDiffAt_id.congr_of_eventuallyEq (identity E h y)).contDiffWithinAt⟩

lemma differential (y : Y) (v : E) : letI := charts E h
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) p y v = v := by
  letI := charts E h
  rw [mfderiv,if_pos ((smooth E h y).mdifferentiableAt (by simp)),
    modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  change fderiv ℝ (chartAt E (p y) ∘ p ∘ (patch E h y).symm) (patch E h y y) v = v
  rw [(identity E h y).fderiv_eq,fderiv_id]
  rfl

lemma of_projection {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {Z : Type} [TopologicalSpace Z] [ChartedSpace D Z] {x : Z} {f : Z → Y}
    {n : WithTop ℕ∞} (hc : ContinuousAt f x)
    (hf : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) n (p ∘ f) x) : letI := charts E h
    ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,E) n f x := by
  letI := charts E h
  rw [contMDiffAt_iff] at hf ⊢
  refine ⟨hc,?_⟩
  have he : (chartAt E (f x) : Y → E) = chartAt E (p (f x)) ∘ p := forward E h _
  simp only [extChartAt,OpenPartialHomeomorph.extend_coe,he]
  exact hf.2
end Pullback
end
end PolarHeat.Riemann
