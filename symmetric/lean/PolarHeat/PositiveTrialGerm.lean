/-
For positive time the cutoff trial varies smoothly in time and pole, uniformly over the spatial variable.
-/
import PolarHeat.ParametricDefect

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
include b

theorem joint_trial (ht : 0 < t) (ha : a ∈ S) (y : X) (n m : ℕ) :
    Vary.Regular E m (fun p : ℝ × E => trial G F r χ n p.2 p.1) (t,a) y := by
  by_cases hy : y ∈ ball x d
  · have hc := (chartAt E x).continuousAt (b.log a ha y hy).2.2
    let A := fun q : (ℝ × E) × E => (q.1.1,q.1.2,Z (q.1.2,q.2))
    have hA : ContDiff ℝ ∞ A :=
      (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk
        (b.moving.log.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
    have hs : ContDiffAt ℝ ∞
        (fun q : ℝ × E × E => Geometry.cutoff (G q.2.1) χ n q.1 q.2.2)
        (A ((t,a),chartAt E x y)) :=
      (b.cutoff.smooth.comp (contDiff_snd.comp contDiff_snd)).contDiffAt.mul
        (((leader_smooth ht (Z (a,chartAt E x y))).comp
          (f:=fun q : ℝ × E × E => (q.1,q.2.2)) (A ((t,a),chartAt E x y)) (contDiffAt_fst.prodMk
          (contDiff_snd.comp contDiff_snd).contDiffAt)).mul
          (Family.series b.moving.tensor b.moving.normal n).contDiffAt)
    refine ⟨chartAt E x,_,hc,(hs.comp _ hA.contDiffAt).of_le
      (WithTop.coe_le_coe.mpr le_top),?_⟩
    filter_upwards [((continuousAt_snd.comp continuousAt_fst)).eventually
      (b.domain.mem_nhds ha),continuousAt_snd.eventually (isOpen_ball.mem_nhds hy)] with q hq hv
    exact b.near hq hv (Geometry.cutoff (G q.1.2) χ n) q.1.1
  have hl : d/2 < dist y x := (half_lt_self b.moving.small).trans_le (not_lt.mp hy)
  apply Vary.vanish
  filter_upwards [(continuousAt_snd.comp continuousAt_fst).eventually (b.domain.mem_nhds ha),
    (continuousAt_snd.dist continuousAt_const).eventually (lt_mem_nhds hl)] with q hq hv
  exact (b.far hq hv n _).1

end Patch
end Moving
end
end PolarHeat.Riemann
