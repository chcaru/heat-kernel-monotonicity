/-
Regularity of the derivative section in the chart on the endomorphism bundle.
-/
import PolarHeat.SmoothComponents

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

open Geometry Tensor

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable [FiniteDimensional ℝ E]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]

open Change

variable {C : Connection E X} {U : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable {k : ℕ∞ω}

set_option maxHeartbeats 600000 in
theorem IsLevi.components_regular (hc : IsLevi C) (hk : k ≤ ∞)
    (hy : ∀ q, SectionAt (k+1) Y q) (p : X) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E →L[ℝ] E) k
      (fun q => ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ,E)) E
        (TangentSpace 𝓘(ℝ,E)) p q p q (C Y q)) p := by
  have he : (fun q => ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ,E)) E
      (TangentSpace 𝓘(ℝ,E)) p q p q (C Y q)) =ᶠ[𝓝 p]
      Levi.components p Y ∘ (chartAt E p) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with q hq
    exact hc.components hq ((hy q).mdifferentiableAt (by simp))
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p) p :=
    contMDiffOn_chart.contMDiffAt ((chartAt E p).open_source.mem_nhds (mem_chart_source E p))
  have ht := contMDiffAt_iff_contDiffAt.mpr (regular_components hk (hy p))
  exact (ht.comp p (hs.of_le hk)).congr_of_eventuallyEq he

end Levi
end
end PolarHeat.Riemann
