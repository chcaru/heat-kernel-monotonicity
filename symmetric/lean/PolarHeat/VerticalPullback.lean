/-
In the joint chart the vertical differential computes the induced metric and the local logarithm recovers each vector.
-/
import PolarHeat.ShotExtension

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
theorem agreement :
    ∀ᶠ q in 𝓝 (chartAt E x x,(0:E)), G q.1 q.2 = induced E (F q.1) q.2 := by
  filter_upwards [(h.good.and he).eventually_nhds] with q hq
  have hh := hq.self_of_nhds
  have ht : Tendsto (fun v : E => (q.1,v)) (𝓝 q.2) (𝓝 q) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hv : Parameters.localMap E (F q.1) x =ᶠ[𝓝 q.2] fun v => P (q.1,v) := by
    filter_upwards [ht.eventually hq] with v hy
    rw [Parameters.localMap,Function.comp_apply,hy.2.2,(chartAt E x).right_inv hy.1.1]
  have hd := ((hh.1.2.1.differentiableAt (by simp)).hasFDerivAt.comp q.2
    ((hasFDerivAt_const q.1 q.2 (𝕜 := ℝ)).prodMk (hasFDerivAt_id q.2))).congr_of_eventuallyEq hv
  have hx : F q.1 q.2 ∈ (chartAt E x).source := by
    rw [hh.2.2]
    exact (chartAt E x).map_target hh.1.1
  ext u v
  rw [hh.2.1,← Parameters.induced_local (hs q.1) hx u v,hv.eq_of_nhds,hd.fderiv]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem coordinates : ∀ᶠ q in 𝓝 (chartAt E x x,(0:E)),
    (L (q.1,chartAt E x (F q.1 q.2))).2 = q.2 := by
  filter_upwards [h.good,h.inv.left,he] with q hq hl hh
  rw [hh.2,(chartAt E x).right_inv hq.1]
  exact congrArg Prod.snd hl
end LocalShot
end
end PolarHeat.Riemann
