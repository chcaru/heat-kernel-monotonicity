/-
A common exponential window for all poles in an open neighborhood.
-/
import PolarHeat.VerticalPullback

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

open scoped unitInterval
open Shot Metric
variable {U : E × E → C(I,E × E)} {L : E × E → E × E} {A : E → E →L[ℝ] E}
    {P : E × E → E} {G : E → E → Form E} {F : E → E → X}

namespace LocalShot

variable (h : LocalShot E x P L)

omit [IsRiemannianManifold 𝓘(ℝ,E) X] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (hs : ∀ p, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (F p))
    (he : ∀ᶠ q in 𝓝 (chartAt E x x,(0:E)), G q.1 q.2 = pull (chartForm x) P q ∧
        F q.1 q.2 = (chartAt E x).symm (P q))
include h he

include hs in
omit [FiniteDimensional ℝ E] in
theorem windows (hn : ∀ p, Normalized (G p)) :
    ∃ r > 0, ∀ᶠ p in 𝓝 (chartAt E x x), Window E (F p) (G p) (ball 0 r) ∧
      F p 0 = (chartAt E x).symm p := by
  have hb : ∀ᶠ p in 𝓝 (chartAt E x x), F p 0 = (chartAt E x).symm p := by
    have ht : Tendsto (fun p => (p,(0:E))) (𝓝 (chartAt E x x)) (𝓝 (chartAt E x x,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [h.base,ht.eventually he] with p hp ht
    rw [ht.2,hp.1]
  obtain ⟨r,hr,hd⟩ := Metric.mem_nhds_iff.mp ((agreement h hs he).and
    ((coordinates h he).and (h.good.and he)))
  refine ⟨r,hr,?_⟩
  filter_upwards [hb,ball_mem_nhds _ hr] with p hp hpr
  have hi {v : E} (hv : v ∈ ball 0 r) : (p,v) ∈ ball (chartAt E x x,0) r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hpr hv
  refine ⟨⟨isOpen_ball,mem_ball_self hr,hs p,?_,rfl,hn p,fun _ hv => (hd (hi hv)).1,
    fun v hv => ?_,fun v hv => ?_⟩,hp⟩
  · intro v hv u hu heq
    have hc (w : E) (hw : w ∈ ball 0 r) : (L (p,chartAt E x (F p w))).2 = w := (hd (hi hw)).2.1
    exact (hc v hv).symm.trans (by rw [heq,hc u hu])
  · have hh := (hd (hi hv)).2.2
    rw [hh.2.1,hh.1.2.2.2.1]
  have hh := (hd (hi hv)).2.2
  rw [hp,hh.2.2]
  exact hh.1.2.2.2.2
end LocalShot
end
end PolarHeat.Riemann
