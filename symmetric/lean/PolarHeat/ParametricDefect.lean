/-
Uniform regularity of the moving forcing on a closed time interval times the manifold.
-/
import PolarHeat.ParametricTrial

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

theorem slab_regular (hn : 2 * (m:ℝ) < -halfDim E + n) (ha : a ∈ S) (y : Slab t X) :
    Vary.Regular (ℝ × E) m (slab G F r χ n t) a y := by
  by_cases hy : y.2 ∈ ball x d
  · have hc := (chartAt E x).continuousAt (b.log a ha y.2 hy).2.2
    have hs := Family.regular_forcing b.moving.tensor b.moving.normal b.cutoff hn
    let A := fun q : E × (ℝ × E) => (q.2.1,q.1,Z (q.1,q.2.2))
    have hA : ContDiff ℝ m A :=
      (contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.prodMk
        ((b.moving.log.of_le (show (m:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp
          (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
    refine ⟨fun v => ((v.1:ℝ),chartAt E x v.2),_,(continuous_subtype_val.comp
      continuous_fst).continuousAt.prodMk (hc.comp continuousAt_snd),(hs.comp hA).contDiffAt,?_⟩
    filter_upwards [continuousAt_fst.eventually (b.domain.mem_nhds ha),
      (continuousAt_snd.comp continuousAt_snd).eventually (isOpen_ball.mem_nhds hy)] with q hq hv
    change (if 0 < (q.2.1 : ℝ) then force G F r χ n q.1 q.2.1 q.2.2 else 0) =
      if 0 < (q.2.1 : ℝ) then defectTerm (G q.1) χ n q.2.1 (Z (q.1,chartAt E x q.2.2)) else 0
    split
    · exact b.near hq hv (defectTerm (G q.1) χ n) _
    rfl
  have hl : d/2 < dist y.2 x :=
    (half_lt_self b.moving.small).trans_le (not_lt.mp hy)
  apply Vary.vanish
  filter_upwards [continuousAt_fst.eventually (b.domain.mem_nhds ha),
    ((continuousAt_snd.comp continuousAt_snd).dist continuousAt_const).eventually
      (lt_mem_nhds hl)] with q hq hv
  unfold slab
  split
  · exact (b.far hq hv n q.2.1).2
  rfl
end Patch
end Moving
end
end PolarHeat.Riemann
