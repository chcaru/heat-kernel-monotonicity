/-
Along an arbitrary differentiable curve the metric speed equals its tangent norm.
-/
import PolarHeat.MixedDistance
import PolarHeat.ManifoldSpeed

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

/-- The first-order metric speed equals the norm of the tangent vector. -/
theorem intrinsic_speed {c : ℝ → X} (hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0) :
    Tendsto (fun t => dist (c 0) (c t) ^ 2 / t^2) (𝓝[≠] 0)
      (𝓝 (‖mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 1‖^2)) := by
  let C := chartAt E (c 0)
  let a := C (c 0)
  let w := deriv (C ∘ c) 0
  let p := fun t => (a,C (c t))
  have h0 : c 0 ∈ C.source := mem_chart_source E _
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C (c 0) :=
    contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds h0)
  have hp : HasDerivAt p (0,w) 0 :=
    (hasDerivAt_const _ a).prodMk (mdifferentiableAt_iff_differentiableAt.mp
      ((hc.mdifferentiableAt (by simp)).comp _ hd)).hasDerivAt
  obtain ⟨U,L,H⟩ := metric_normal (E := E) (c 0)
  have hl := (H.smooth.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have ht := (hasDerivAt_iff_tendsto_slope_zero.mp (hl.comp_hasDerivAt (0:ℝ) hp)).snd_nhds
  have ht' : Tendsto (fun t => t⁻¹ • (L (p t)).2) (𝓝[≠] (0:ℝ)) (𝓝 w) := by
    simpa only [Function.comp_apply,zero_add,show p 0 = (a,a) from rfl,show L (a,a) = (a,0) from H.base,
      Prod.smul_snd,show ∀ y : E × E, (y - (a,0)).2 = y.2 from by intro y; exact sub_zero _,H.vertical] using ht
  let F := fun v : E => chartForm (c 0) a v v
  have hf : Continuous F := by unfold F; fun_prop
  rw [← chart_speed hd h0]
  apply ((hf.tendsto w).comp ht').congr'
  have hm : Tendsto p (𝓝[≠] 0) (𝓝 (a,a)) :=
    hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hm.eventually (local_minimal H),hm.eventually H.endpoints_eq,
    (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (C.open_source.mem_nhds h0)] with t he he' hct
  have he₁ : (L (p t)).1 = a := congrArg Prod.fst he'
  change dist (C.symm (C (c 0))) (C.symm (C (c t))) ^ 2 / 2 =
    chartForm (c 0) (L (p t)).1 (L (p t)).2 (L (p t)).2 / 2 at he
  rw [he₁,C.left_inv h0,C.left_inv hct] at he
  have he₂ := (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp he
  simp only [Function.comp_apply,F,map_smul,_root_.smul_apply,smul_eq_mul,he₂,
    div_eq_mul_inv,← inv_pow]
  ring

end
end PolarHeat.Riemann
