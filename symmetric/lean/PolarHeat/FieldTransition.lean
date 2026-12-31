/-
The transition differential relates vector field coordinates throughout a chart overlap.
-/
import PolarHeat.RecoverChartedField
import PolarHeat.IsometryPullback
import PolarHeat.ChristoffelMap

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

abbrev overlap (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ChartedSpace E X] (p q : X) := transition E E (IsometryEquiv.refl X) p q

theorem field_transition (hz : z ∈ (overlap E p q).source)
    (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    fderiv ℝ (overlap E p q) z (coord p Y z) = coord q Y (overlap E p q z) := by
  let P := overlap E p q
  obtain ⟨ha,hb⟩ := in_overlap.mp hz
  have hc : P z ∈ (chartAt E q).target := (chartAt E q).map_source hb
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E q).symm (P z) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E q).open_target.mem_nhds hc)
  have hd : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) P z :=
    mdifferentiableAt_iff_differentiableAt.mpr ((regular hz).differentiableAt (by simp))
  have he : (chartAt E q).symm ∘ P =ᶠ[𝓝 z] (chartAt E p).symm := by
    filter_upwards [P.open_source.mem_nhds hz] with w hw using image_eq hw
  have hi := mfderiv_comp z (hs.mdifferentiableAt (by simp)) hd
  rw [he.mfderiv_eq,mfderiv_eq_fderiv] at hi
  apply (invertible hc).injective
  rw [recover hc]
  refine (DFunLike.congr_fun hi.symm (coord p Y z)).trans ?_
  refine (recover ha Y).trans ?_
  let t : X → E := fun y => Y y
  exact congrArg t he.self_of_nhds.symm

end Levi
end
end PolarHeat.Riemann
