/-
In local coordinates the derivative of the covering map pulls back the chart metric, even without any ambient distance assumption.
-/
import PolarHeat.CoverChartDomain

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

open Geometry Change Set
namespace RiemannianCover

variable {p : X → Y} (c : RiemannianCover F E p) {x : X} {y : Y} {z : E}

include c

lemma regular_chart (hz : z ∈ overlap E F p x y) :
    ContDiffAt ℝ ∞ (coordinates E F p x y) z := by
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hz.1)
  have ht : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y) (p ((chartAt E x).symm z)) :=
    contMDiffOn_chart.contMDiffAt ((chartAt F y).open_source.mem_nhds hz.2)
  exact contMDiffAt_iff_contDiffAt.mp
    (ht.comp (f := p ∘ (chartAt E x).symm) z ((c.2.2.1.contMDiff _).comp z hs))

theorem maps_metric (hz : z ∈ overlap E F p x y) (v w : E) :
    chartForm x z v w =
      chartForm y (coordinates E F p x y z) (fderiv ℝ (coordinates E F p x y) z v)
        (fderiv ℝ (coordinates E F p x y) z w) := by
  let q := coordinates E F p x y
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E x).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E x).open_target.mem_nhds hz.1)
  have hu : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F y).symm (q z) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt F y).open_target.mem_nhds
      ((chartAt F y).map_source hz.2))
  have he : (chartAt F y).symm ∘ q =ᶠ[𝓝 z] p ∘ (chartAt E x).symm := by
    filter_upwards [(c.domain x y).mem_nhds hz] with a ha using (chartAt F y).left_inv ha.2
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,F))
  rw [mfderiv_comp z (hu.mdifferentiableAt (by simp))
    (mdifferentiableAt_iff_differentiableAt.mpr ((c.regular_chart hz).differentiableAt (by simp))),
    mfderiv_eq_fderiv, mfderiv_comp z
      ((c.2.2.1.contMDiff _).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))] at hd
  rw [chartForm_eq,chartForm_eq,metric,metric,← c.2.2.2]
  let B (b : Y) (A : E →L[ℝ] F) := @inner ℝ (TangentSpace 𝓘(ℝ,F) b) _ (A v) (A w)
  have H : (chartAt F y).symm (q z) = p ((chartAt E x).symm z) := he.eq_of_nhds
  have H₁ := congrArg (B ((chartAt F y).symm (q z))) hd
  have H₂ := congrArg (fun b => B b ((mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) p ((chartAt E x).symm z)).comp
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E x).symm z))) H
  exact (H₁.trans H₂).symm

end RiemannianCover
end
end PolarHeat.Riemann
