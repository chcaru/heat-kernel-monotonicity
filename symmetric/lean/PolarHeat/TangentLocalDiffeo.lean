/-
A smooth covering and a pullback identity for the metric suffice for a metric local cover.
-/
import PolarHeat.MixedCoverLength

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace LocalCover

open Set Metric

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]
    [IsRiemannianManifold 𝓘(ℝ,F) Y] {p : Y → X}
    (hp : IsLocalDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ p)
    (hv : ∀ y, ∀ v : TangentSpace 𝓘(ℝ,F) y, ‖mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p y v‖ = ‖v‖)
include hp hv

theorem of_local_diffeo (ho : Function.Surjective p) (hc : IsCoveringMap p) :
    LocalCover p := by
  refine ⟨ho,hc,fun y => ?_⟩
  obtain ⟨φ,hy,he⟩ := hp y
  let f := φ.symm.toOpenPartialHomeomorph
  have hx : p y ∈ f.source := by rw [he hy]; exact φ.map_source hy
  obtain ⟨d,hd,hm⟩ := Metric.mem_nhds_iff.mp (f.open_source.mem_nhds hx)
  let r := d/3
  have hr : 0 < r := by unfold r;positivity
  have hu : ball (p y) (3*r) ⊆ f.source := by rwa [show 3*r = d by unfold r;ring]
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (f.open_target.mem_nhds (show y ∈ f.target from hy))
      (hp.contMDiff.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds (p y) hr)))
  have hg : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) 1 f f.source :=
    φ.symm.contMDiffOn.of_le (by simp)
  exact ⟨s,hs,fun u ha v hb' => local_length hp hv (f:=f) he hg hr hu
    (hb ha).1 (hb hb').1 (hb ha).2 (hb hb').2⟩

end LocalCover

end
end PolarHeat.Riemann
