/-
A uniform ball in one chart containing every sufficiently short competing curve.
-/
import PolarHeat.RadiusBound
import PolarHeat.NormalStationary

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


omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma inside_short {r : ℝ} {γ : ℝ → X} (hc : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E) 1 γ)
    (ha : dist (γ 0) x < r/2)
    (hl : pathELength 𝓘(ℝ,E) γ 0 1 < ENNReal.ofReal (r/2)) :
    Set.MapsTo γ I (Metric.ball x r) := by
  intro t ht
  have hu := (riemannianEDist_le_pathELength hc.contMDiffOn rfl rfl ht.1).trans
    (pathELength_mono le_rfl ht.2)
  rw [← IsRiemannianManifold.out,edist_dist,dist_comm] at hu
  have hv : dist (γ t) (γ 0) < r/2 := by
    exact lt_of_not_ge (fun h => (hu.trans_lt hl).not_ge (ENNReal.ofReal_le_ofReal h))
  rw [Metric.mem_ball]
  linarith [dist_triangle (γ t) (γ 0) x]

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X] in
lemma good_ball (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ (chartAt E x).source ∧
      ∀ a ∈ Metric.ball x r, ∀ b ∈ Metric.ball x r,
        Geometry.Test (chartForm x) (Geometry.cost (chartForm x) L)
          (chartAt E x a,chartAt E x b) := by
  have hc := (chartAt E x).continuousAt (mem_chart_source E x)
  have he : ∀ᶠ p in 𝓝 (x,x), p.1 ∈ (chartAt E x).source ∧
      Geometry.Test (chartForm x) (Geometry.cost (chartForm x) L)
        (chartAt E x p.1,chartAt E x p.2) :=
    (continuousAt_fst.eventually ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))).and
      ((hc.prodMap (p := (x,x)) hc).eventually H.test)
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨r,hr,fun a ha => (hh (a,a) ?_).1,fun a ha b hb => (hh (a,b) ?_).2⟩
  · exact (show max (dist a x) (dist a x) < r from max_lt ha ha)
  · exact (show max (dist a x) (dist b x) < r from max_lt ha hb)

end
end PolarHeat.Riemann
