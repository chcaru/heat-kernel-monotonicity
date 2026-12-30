/-
Uniform moving normal windows and logarithms for an arbitrary Riemannian manifold.
-/
import PolarHeat.WindowLogarithm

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

open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

structure Moving (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (x : X) (G : E → E → Form E) (F : E → E → X) (Z : E × E → E) (r d : ℝ) : Prop where
  radius : 0 < r
  small : 0 < d
  tensor : ContDiff ℝ ∞ (Function.uncurry G)
  normal : ∀ p, Normalized (G p)
  log : ContDiff ℝ ∞ Z
  near : ∀ᶠ p in 𝓝 (chartAt E x x), Window E (F p) (G p) (ball 0 r) ∧
    F p 0 = (chartAt E x).symm p ∧ dist (F p 0) x < d / 4 ∧
    ∀ y ∈ ball x d, Z (p,chartAt E x y) ∈ ball 0 r ∧ F p (Z (p,chartAt E x y)) = y ∧
      y ∈ (chartAt E x).source

theorem moving (x : X) : ∃ G F Z r d, Moving E x G F Z r d := by
  obtain ⟨P,L,h⟩ := local_shot (E := E) x
  obtain ⟨G,F,hg,hn,hf,he⟩ := h.globalize
  obtain ⟨r,hr,hw⟩ := h.windows hf he hn
  obtain ⟨Z,hZ,hc⟩ := h.logarithm he hr
  obtain ⟨d,hd,hl⟩ := Metric.mem_nhds_iff.mp hc
  have ht := ((chartAt E x).symm.continuousAt ((chartAt E x).map_source
    (mem_chart_source E x))).tendsto
  rw [(chartAt E x).left_inv (mem_chart_source E x)] at ht
  refine ⟨G,F,Z,r,d,hr,hd,hg,hn,hZ,?_⟩
  filter_upwards [hw,ht.eventually (ball_mem_nhds x (show 0 < d/4 by positivity)),
    ball_mem_nhds (chartAt E x x) hd] with p hp hpd hpr
  refine ⟨hp.1,hp.2,by rw [hp.2];exact hpd,fun y hy => ?_⟩
  exact hl (show (p,y) ∈ ball (chartAt E x x,x) d by rw [mem_ball,Prod.dist_eq];exact max_lt hpr hy)
end
end PolarHeat.Riemann
