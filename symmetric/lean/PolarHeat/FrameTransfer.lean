/-
Transfer each ordered component to any working chart with unit input vectors.
-/
import PolarHeat.MetricOverlap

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

open Change Geometry.Tensor

set_option maxHeartbeats 650000 in
theorem frame_transfer {U : Set E} (ho : IsOpen U)
    (hx : x ∈ (chartAt E p).source) (hu : chartAt E p x ∈ U)
    (hd : ContDiffOn ℝ ∞ (inChart E f p) U)
    {n : ℕ} (i : Fin n → Fin (Module.finrank ℝ E)) :
    ∃ v : Fin n → E, (∀ j, chartForm p (chartAt E p x) (v j) (v j) = 1) ∧
    covariant (chartForm x) (inChart E f x) n
      (chartAt E x x,fun j => frame E x (i j)) =
    covariant (chartForm p) (inChart E f p) n (chartAt E p x,v) := by
  let T := transition E E (IsometryEquiv.refl X) x p
  let b := chartAt E x x
  have he : (chartAt E x).symm b = x := (chartAt E x).left_inv (mem_chart_source E x)
  have hb : b ∈ T.source := in_overlap.mpr
    ⟨(chartAt E x).map_source (mem_chart_source E x),by rw [he]; exact hx⟩
  have ht : T b = chartAt E p x := congrArg (chartAt E p) he
  have hn := T.continuousAt hb (ho.mem_nhds (ht.symm ▸ hu : T b ∈ U))
  refine ⟨fun j => fderiv ℝ T b (frame E x (i j)),fun j => ?_,?_⟩
  · rw [←ht,pullback hb,frame_unit]
  rw [← ht]
  refine covariant_push (ϕ := T) _ ?_
  filter_upwards [T.open_source.mem_nhds hb,hn] with a ha hau
  obtain ⟨h₁,h₂,h₃⟩ := chart_pull ha
  exact ⟨h₁,h₂,h₃,hd.contDiffAt (ho.mem_nhds hau),congrArg f (image_eq ha).symm⟩
end
end PolarHeat.Riemann
