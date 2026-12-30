/-
The transition differential transports the speed form. Polarization identifies its bilinear extension.
-/
import PolarHeat.SpeedAtlas

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]
namespace SpeedAtlas
variable (h : SpeedAtlas E X)
include h

omit [FiniteDimensional ℝ E] in
lemma overlap (x : X) :
    ∀ᶠ z in 𝓝 x, ∀ v : E,
      let D := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symmL ℝ z
      h.form x (chartAt E x z) v v = ‖(show E from D v)‖^2 := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E _
  filter_upwards [e.open_source.mem_nhds hx,(e.continuousAt hx).eventually (h.speed x)]
    with z hz hs
  intro v
  let f := chartAt E z
  let a : ℝ → E := fun t => e z + t • v
  have ha : HasDerivAt a v 0 := by
    simpa [a] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (e z)
  have h₀ : a 0 = e z := by simp [a]
  have hz' : e.symm (e z) = z := e.left_inv hz
  have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm (e z) :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hz))
  have hf : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ f (e.symm (e z)) := by
    rw [hz']
    exact contMDiffOn_chart.contMDiffAt (f.open_source.mem_nhds (mem_chart_source E z))
  have hd := (contMDiffAt_iff_contDiffAt.mp (hf.comp (e z) hg)).differentiableAt (by simp)
  have hu : ContinuousAt (e.symm ∘ a) 0 := (h₀.symm ▸ hg.continuousAt).comp ha.continuousAt
  have hm := h.at_center (x := z) (show (e.symm ∘ a) 0 = z by rw [Function.comp_apply,h₀,hz'])
    hu (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) ha h₀.symm)
  have ht := hs a v h₀ ha
  rw [hz'] at ht
  dsimp only
  rw [TangentBundle.symmL_trivializationAt_eq_core hz,tangentBundleCore_coordChange_achart]
  simpa only [extChartAt,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
    using! tendsto_nhds_unique ht hm

omit [FiniteDimensional ℝ E] in
lemma metric (x : X) :
    ∀ᶠ z in 𝓝 x, ∀ v w : E,
      let D := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symmL ℝ z
      h.form x (chartAt E x z) v w = ⟪(show E from D v),(show E from D w)⟫ := by
  have hc := (chartAt E x).continuousAt (mem_chart_source E x)
  filter_upwards [h.overlap x,hc.eventually (h.symmetric x)] with z hz hs
  intro v w
  let D : E →L[ℝ] E := (trivializationAt E (TangentSpace 𝓘(ℝ,E)) x).symmL ℝ z
  let g := h.form x (chartAt E x z)
  have hD (u : E) : g u u = ‖D u‖^2 := hz u
  have hh := hD (v+w)
  change g v w = ⟪D v,D w⟫
  simp only [map_add,add_apply,norm_add_sq_real,← hD] at hh
  have hs' : g w v = g v w := hs w v
  linarith
end SpeedAtlas
end
end PolarHeat.Riemann
