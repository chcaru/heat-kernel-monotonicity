/-
A vector field applied to a scalar function has the expected directional derivative in the chart.
-/
import PolarHeat.RecoverChartedField

open Bundle Manifold Filter VectorField
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace Levi

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

variable {p q : X} {z : E} {Y Z : (x : X) → TangentSpace 𝓘(ℝ,E) x}

variable {f : X → ℝ}

theorem field_action (hz : z ∈ (chartAt E p).target)
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f ((chartAt E p).symm z))
    (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) :
    inChart E (fun y => mvfderiv 𝓘(ℝ,E) f y (Y y)) p z =
      fderiv ℝ (inChart E f p) z (coord p Y z) := by
  have hs : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (chartAt E p).symm z :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt E p).open_target.mem_nhds hz)
  have hd := mfderiv_comp z hf (hs.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at hd
  refine Eq.trans ?_ (DFunLike.congr_fun hd.symm (coord p Y z))
  change mvfderiv 𝓘(ℝ,E) f ((chartAt E p).symm z) (Y _) =
    mvfderiv 𝓘(ℝ,E) f ((chartAt E p).symm z)
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (chartAt E p).symm z (coord (E:=E) p Y z))
  rw [recover hz]

end Levi
end
end PolarHeat.Riemann
