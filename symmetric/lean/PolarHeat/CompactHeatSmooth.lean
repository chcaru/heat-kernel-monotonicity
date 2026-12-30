/-
Spatial smoothing for both endpoints of the classical heat kernel on an arbitrary compact Riemannian manifold.
-/
import PolarHeat.SectionSmoothing
import PolarHeat.ClassicalSandwich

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
open scoped ENNReal

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t s : ℝ}
namespace HeatKernel
variable (k : HeatKernel E μ K)
include k

theorem smooth_rows (ht : 0 < t) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,C(X,ℝ)) ∞ (k.sectionAt t) := by
  intro x
  obtain ⟨G,F,Z,r,d,h⟩ := moving (E := E) x
  obtain ⟨χ,S,b⟩ := h.patch
  have hd := (b.smooth_section k ht).contDiffAt (b.domain.mem_nhds b.center)
  have hx := mem_chart_source E x
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x) x :=
    contMDiffOn_chart.contMDiffAt ((chartAt E x).open_source.mem_nhds hx)
  apply ((contMDiffAt_iff_contDiffAt.mpr hd).comp x hc).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply,(chartAt E x).left_inv hy]

theorem smooth_endpoints (t : ℝ) (ht : 0 < t) :
    ContMDiff (𝓘(ℝ,E).prod 𝓘(ℝ,E)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry (K t)) := by
  haveI := k.volume.1
  have hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Lp ℝ 2 μ) ∞ (k.signal (t/2)) :=
    (ContinuousMap.toLp 2 μ ℝ).contMDiff.comp (k.smooth_rows (half_pos ht))
  have he : Function.uncurry (K t) =
      fun p : X × X => ⟪k.signal (t/2) p.1,k.signal (t/2) p.2⟫ := by
    funext p
    rw [k.signal_pair k.balance (half_pos ht) (half_pos ht),add_halves]
    rfl
  rw [he]
  exact ((innerSL ℝ (E := Lp ℝ 2 μ)).contMDiff.comp (hs.comp contMDiff_fst)).clm_apply
    (hs.comp contMDiff_snd)

end HeatKernel
end
end PolarHeat.Riemann
