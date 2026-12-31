/-
Leibniz identity for the connection on tangent fields.
-/
import PolarHeat.CoordinateConnection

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

theorem leibniz {f : X → ℝ} (hY : FieldAt Y p)
    (hf : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p) :
    connection (f • Y) p = f p • connection Y p +
      (mvfderiv 𝓘(ℝ,E) f p).smulRight (Y p) := by
  ext v
  rw [connection_apply,_root_.add_apply,_root_.smul_apply,
    connection_apply,field_smul,fderiv_fun_smul (scalar hf).1 (diff hY),
    _root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply,at_center]
  have ha : inChart E f p (chartAt E p p) = f p :=
    congrArg f ((chartAt E p).left_inv (mem_chart_source E p))
  have he := map_smul (coefficients (chartForm (E:=E) p) (chartAt E p p) v) (f p) (Y p : E)
  rw [ha,(scalar hf).2]
  have hi (a b c : E) : f p • a + b + f p • c = f p • (a + c) + b := by
    rw [smul_add,add_right_comm]
  let y : E := Y p
  exact (congrArg (fun z : E => f p • fderiv ℝ (coord p Y) (chartAt E p p) v +
    (mvfderiv 𝓘(ℝ,E) f p) v • y + z) he).trans (hi ..)

end Levi
end
end PolarHeat.Riemann
