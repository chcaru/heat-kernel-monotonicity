/-
The smooth coordinate changes are analytic. At an overlap, pass
through the exponential chart centered at the point in question.
The transition into the centered chart is analytic by the local
matrix logarithm, and reverses by the analytic inverse theorem.
-/
import MetricHeat.Group
import MatrixHeat.Series

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat
open scoped Manifold

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n}

theorem reverse_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (e : OpenPartialHomeomorph E E) {x : E} (hx : x ∈ e.target)
    (h : AnalyticAt ℝ e (e.symm x)) (h' : DifferentiableAt ℝ e.symm x) :
    AnalyticAt ℝ e.symm x := by
  have hl : (e.symm ∘ e) =ᶠ[𝓝 (e.symm x)] id :=
    e.eventually_left_inverse (e.map_target hx)
  have hr : (e ∘ e.symm) =ᶠ[𝓝 x] id := e.eventually_right_inverse hx
  have h1 := hl.fderiv_eq (𝕜 := ℝ)
  have h2 := hr.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (by rwa [e.right_inv hx] : DifferentiableAt ℝ e.symm (e (e.symm x)))
    h.differentiableAt,e.right_inv hx,fderiv_id] at h1
  rw [fderiv_comp _ h.differentiableAt h',fderiv_id] at h2
  exact e.analyticAt_symm (i := ContinuousLinearEquiv.equivOfInverse' _ _ h2 h1) hx h rfl

theorem real_patch (h : Axes X) (g : SU n) (x : Params d) :
    AnalyticAt ℝ (fun v => (h.patch g v).val) x :=
  analyticAt_const.fun_mul ((NormedSpace.exp_analytic (𝕂 := ℝ) _).comp
    ((mix X).analyticAt x))

theorem transition_to (h : Axes X) (g a : SU n) (x : Params d) (hx : h.patch g x = a) :
    AnalyticAt ℝ (fun y => localCoord X a (h.patch g y).val) x := by
  have hh : AnalyticAt ℝ (localCoord X a) (h.patch g x).val := by
    rw [hx]
    exact (coord_analytic X a).analyticAt
  exact hh.comp (f := fun y => (h.patch g y).val) (real_patch h g x)

theorem transition_from (h : Axes X) (g a : SU n) (hg : g ∈ (h.coordChart a).source) :
    AnalyticAt ℝ (fun y => localCoord X a (h.patch g y).val) 0 := by
  let e := (h.coordChart a).symm.trans (h.coordChart g)
  have hx : (0 : Params d) ∈ e.target := by
    have hz := (h.coordChart g).map_source (h.center_mem g)
    change localCoord X g g.val ∈ _ at hz
    rw [localCoord_center] at hz
    refine ⟨hz,?_⟩
    change h.patch g 0 ∈ (h.coordChart a).source
    rwa [h.patch_zero]
  have he : h.patch a (e.symm 0) = g := by
    change (h.coordChart a).symm (h.coordChart a (h.patch g 0)) = g
    rw [h.patch_zero,(h.coordChart a).left_inv hg]
  have hd := h.transition g h a 0 (by rwa [h.patch_zero])
  exact reverse_chart e hx (transition_to h a g _ he) (hd.differentiableAt (by simp))

theorem transition_at (h : Axes X) (g a : SU n) (x : Params d)
    (hx : h.patch g x ∈ (h.coordChart a).source) :
    AnalyticAt ℝ (fun y => localCoord X a (h.patch g y).val) x := by
  let b := h.patch g x
  let F := fun y => localCoord X b (h.patch g y).val
  have he : F x = 0 := localCoord_center X b
  have hf : AnalyticAt ℝ F x := transition_to h g b x rfl
  have ht : AnalyticAt ℝ (fun z => localCoord X a (h.patch b z).val) (F x) := by
    rw [he]
    exact transition_from h b a hx
  refine (ht.fun_comp hf).congr ?_
  have hm : Tendsto (h.patch g) (𝓝 x) (𝓝 b) := (h.patch_continuous g).tendsto _
  filter_upwards [hm.eventually (h.write_coord b)] with y hy
  change localCoord X a (h.patch b (localCoord X b (h.patch g y).val)).val = _
  rw [hy]

theorem analytic_manifold (h : Axes X) :
    letI := h.atlasData
    IsManifold 𝓘(ℝ,Params d) ω (SU n) := by
  letI := h.atlasData
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨g,rfl⟩ : ∃ g, h.coordChart g = e := he
  obtain ⟨a,rfl⟩ : ∃ a, h.coordChart a = e' := he'
  intro x hx
  exact (transition_at h g a x hx.1.2).contDiffAt.contDiffWithinAt

end
end HeatKernel.FirstFoot.AnalyticMix
