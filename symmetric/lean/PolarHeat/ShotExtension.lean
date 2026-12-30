/-
Extend the vertical metric and local exponentials globally while preserving normalization for all parameters.
-/
import PolarHeat.MovingNormal
import PolarHeat.ShotRetraction
import PolarHeat.MetricWindow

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

include h

set_option maxHeartbeats 750000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem globalize :
    ∃ (G : E → E → Form E) (F : E → E → X),
      ContDiff ℝ ∞ (Function.uncurry G) ∧ (∀ p, Normalized (G p)) ∧
      (∀ p, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (F p)) ∧
      ∀ᶠ q in 𝓝 (chartAt E x x,(0:E)), G q.1 q.2 = pull (chartForm x) P q ∧
        F q.1 q.2 = (chartAt E x).symm (P q) := by
  obtain ⟨r,hr,he,hg,hb⟩ := Shot.retract h.good h.base
  let G := pull (chartForm x) P ∘ r
  let F := (chartAt E x).symm ∘ P ∘ r
  have hd : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    exact fun q => (hg q).2.2.1.1.comp q hr.contDiffAt
  refine ⟨Function.curry G,Function.curry F,hd,fun p => ?_,fun p v => ?_,?_⟩
  · refine ⟨hd.comp (contDiff_const.prodMk contDiff_id),fun v => (hg (p,v)).2.2.1.2,?_⟩
    obtain ⟨y,hy,hpy⟩ := hb p
    exact (congrArg (pull (chartForm x) P) hpy).trans hy.2
  · have ht : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm (P (r (p,v))) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds (hg (p,v)).1)
    have hm := (hg (p,v)).2.1.comp (p,v) hr.contDiffAt
    have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun u => P (r (p,u))) v :=
      contMDiffAt_iff_contDiffAt.mpr (hm.comp v ((contDiffAt_const (c := p)).prodMk contDiffAt_id))
    have hcomp := ht.comp v hh
    exact hcomp
  filter_upwards [he] with q hq
  exact ⟨congrArg (pull (chartForm x) P) hq, congrArg ((chartAt E x).symm ∘ P) hq⟩
end LocalShot
end
end PolarHeat.Riemann
