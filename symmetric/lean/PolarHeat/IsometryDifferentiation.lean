/-
Recover the coordinate differential at all nearby points from fixed infinitesimal motions.
-/
import PolarHeat.IsometryGenerator

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Reflections
variable (R : Reflections E X) (p : X)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

def slopes (f : X → ℝ) (x : X) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun z => f (R.motion p z x)) (chartAt E p p)

def inverseFrame (z : E) := (R.generator p z).inverse

theorem inverseFrame_smooth : ContDiffAt ℝ ∞ (R.inverseFrame p) (chartAt E p p) :=
  (R.invertible p).contDiffAt_map_inverse.comp _ (R.gen_smooth p)

theorem action_deriv :
    ∀ᶠ z in 𝓝 (chartAt E p p), HasFDerivAt (fun w => R.actionMap p (w,z))
      (R.generator p z) (chartAt E p p) := by
  let a := chartAt E p p
  have ht : Tendsto (fun z => (a,z)) (𝓝 a) (𝓝 (a,a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have ht' : ContDiffAt ℝ 1 (R.actionMap p) (a,a) := (R.action_smooth p).of_le (by simp)
  filter_upwards [ht.eventually (ht'.eventually (by norm_num))]
    with z hz
  have ha : HasFDerivAt (fun w => (w,z)) (ContinuousLinearMap.inl ℝ E E) a :=
    (hasFDerivAt_id a).prodMk (hasFDerivAt_const z a)
  exact (hz.differentiableAt one_ne_zero).hasFDerivAt.comp
    (f := fun w => (w,z)) a ha

theorem express : ∀ᶠ z in 𝓝 (chartAt E p p), ∀ f : X → ℝ,
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f →
    fderiv ℝ (inChart E f p) z = (R.slopes p f ((chartAt E p).symm z)).comp
      (R.inverseFrame p z) := by
  let e := chartAt E p
  let a := e p
  filter_upwards [R.action_deriv p,R.near p,
    e.open_target.mem_nhds (e.map_source (mem_chart_source E p))] with z hd hi hz f hf
  have he : R.actionMap p (a,z) = z := by
    unfold actionMap
    rw [R.stationary,e.right_inv hz]
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hz)
  have hu : DifferentiableAt ℝ (inChart E f p) (R.actionMap p (a,z)) := by
    rw [he]
    exact (contMDiffAt_iff_contDiffAt.mp ((hf _).comp z hc)).differentiableAt (by simp)
  have h := hu.hasFDerivAt.comp (f := fun w => R.actionMap p (w,z)) a hd
  have hr : (fun w => f (R.motion p w (e.symm z))) =ᶠ[𝓝 a]
      inChart E f p ∘ (fun w => R.actionMap p (w,z)) := by
    have ht : Tendsto (fun w => R.motion p w (e.symm z)) (𝓝 a) (𝓝 (e.symm z)) := by
      simpa only [R.stationary] using (R.motion_smooth p (e.symm z)).continuousAt.tendsto
    filter_upwards [ht.eventually (e.open_source.mem_nhds (e.map_target hz))] with w hw
    exact congrArg f (e.left_inv hw).symm
  have eq : R.slopes p f (e.symm z) =
      (fderiv ℝ (inChart E f p) z).comp (R.generator p z) := by
    rw [slopes,hr.fderiv_eq,h.fderiv,he]
  rw [eq,inverseFrame,ContinuousLinearMap.comp_assoc,hi.self_comp_inverse]
  rfl
end Reflections

end
end PolarHeat.Riemann
