/-
Uniform normal coordinates for every pair near the diagonal on a Riemannian manifold.
-/
import PolarHeat.ShotDistance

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
    {P : E × E → E} {G : E × E → Form E}

structure LocalShot (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (x : X) (P : E × E → E) (L : E × E → E × E) : Prop where
  inv : LocalInverse (paired P) L (chartAt E x x,0)
  base : ∀ᶠ p in 𝓝 (chartAt E x x), P (p,0) = p ∧ pull (chartForm x) P (p,0) = innerSL ℝ
  good : ∀ᶠ q in 𝓝 (chartAt E x x,(0:E)), P q ∈ (chartAt E x).target ∧
    ContDiffAt ℝ ∞ P q ∧ (ContDiffAt ℝ ∞ (pull (chartForm x) P) q ∧ Positive (pull (chartForm x) P q)) ∧
    pull (chartForm x) P q q.2 = innerSL ℝ q.2 ∧
    dist ((chartAt E x).symm (P q)) ((chartAt E x).symm q.1) = ‖q.2‖

theorem local_shot (x : X) : ∃ P L, LocalShot E x P L := by
  obtain ⟨U,Z,H⟩ := metric_normal (E := E) x
  obtain ⟨A,hA⟩ := chart_frame (E := E) x
  have B : Shot.frame (chartForm x) (chartAt E x x) A := hA
  let P := arrival A U
  let a := chartAt E x x
  have hp := Shot.regular H B
  have hb := Shot.base (A := A) H
  have ht : ∀ᶠ q in 𝓝 (a,(0:E)), P q ∈ (chartAt E x).target := by
    have hn := hp.self_of_nhds.continuousAt.tendsto
    rw [hb.self_of_nhds] at hn
    exact hn.eventually ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source
      (mem_chart_source E x)))
  have hd := pull_smooth (g := chartForm x) (P := P) (hp.and
    (ht.mono fun _ h => (chartForm_smooth x).contDiffAt ((chartAt E x).open_target.mem_nhds h)))
  have hr := Shot.radial H B
  have hz := radial_zero hd hr
  obtain ⟨⟨L,hl⟩,hpos⟩ := Shot.nearby hz.self_of_nhds (hp.and
    (ht.mono fun _ h => positive_chart h))
  exact ⟨P,L,hl,hb.and hz,ht.and (hp.and ((hd.and hpos).and (hr.and (shot_distance H B))))⟩
end
end PolarHeat.Riemann
