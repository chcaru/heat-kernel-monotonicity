/-
Covariant derivative of a vector field in the tangent-space model at its base point.
-/
import PolarHeat.ChartedScalarDerivative
import PolarHeat.BilinearSymbols
import PolarHeat.ChartForm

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

def connection (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) (x : X) :
    TangentSpace 𝓘(ℝ,E) x →L[ℝ] TangentSpace 𝓘(ℝ,E) x :=
  (fderiv ℝ (coord x Y) (chartAt E x x) +
    (coefficients (chartForm (E:=E) x) (chartAt E x x)).flip (Y x) : E →L[ℝ] E)

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem connection_apply (Y : (x : X) → TangentSpace 𝓘(ℝ,E) x) (v : TangentSpace 𝓘(ℝ,E) p) :
    connection Y p v =
      (fderiv ℝ (coord p Y) (chartAt E p p) v +
      coefficients (chartForm (E:=E) p) (chartAt E p p) v (Y p) : E) := rfl

theorem add (hY : FieldAt Y p) (hZ : FieldAt Z p) :
    connection (Y+Z) p = connection Y p + connection Z p := by
  ext v
  rw [connection_apply,_root_.add_apply,connection_apply,connection_apply,
    field_add,fderiv_fun_add (diff hY) (diff hZ)]
  rw [_root_.add_apply]
  have he := map_add (coefficients (chartForm (E:=E) p) (chartAt E p p) v) (Y p : E) (Z p : E)
  exact (congrArg (_ + ·) he).trans (add_add_add_comm ..)

end Levi
end
end PolarHeat.Riemann
