/-
Every smooth Riemannian chart carries the local endpoint construction.
-/
import PolarHeat.NormalStationary
import PolarHeat.ChartForm

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]


omit [FiniteDimensional ℝ E] in
lemma lift_inj {x : X} {z : E} (hz : z ∈ (chartAt E x).target) :
    Function.Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z) := by
  let e := chartAt E x
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm z :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hz)
  have ht : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (e.symm z) :=
    contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (e.map_target hz))
  have he : e ∘ e.symm =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz] with y hy
    exact e.right_inv hy
  have hd := mfderiv_comp z (ht.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at hd
  intro v w h
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z v =
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e.symm z w at h
  have heq := congrArg (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e (e.symm z)) h
  exact (DFunLike.congr_fun hd v).trans (heq.trans (DFunLike.congr_fun hd w).symm)

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

omit [FiniteDimensional ℝ E] in
lemma positive_chart {x : X} {z : E} (hz : z ∈ (chartAt E x).target) :
    Positive (chartForm x z) := by
  let D := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z
  refine ⟨fun u v => real_inner_comm (D v) (D u),fun v hv => ?_⟩
  have hn : D v ≠ 0 := fun h => hv (lift_inj hz (h.trans (map_zero D).symm))
  exact real_inner_self_pos.mpr hn

lemma metric_normal [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ,E) x)] (x : X) :
    ∃ U L, Geometry.Normal (chartForm x) (chartAt E x x) U L := by
  apply normal_exists
  filter_upwards [(chartAt E x).open_target.mem_nhds
    ((chartAt E x).map_source (mem_chart_source E x))] with z hz
  exact ⟨(chartForm_smooth x).contDiffAt ((chartAt E x).open_target.mem_nhds hz),
    positive_chart hz⟩

end
end PolarHeat.Riemann
