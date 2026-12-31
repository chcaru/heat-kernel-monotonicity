/-
Differentiate a tensor field evaluated on varying directions.
-/
import PolarHeat.VerticalTuple

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace Geometry.Tensor

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} {x : E} {g : E → Form E} {h : F → Form F}

variable {n : ℕ} {u : E → ℝ} {v : Fin n → E}

open Function

variable {T : Args E n → ℝ}

variable {V : Fin n → E → E}

theorem evaluate (hd : DifferentiableAt ℝ T (x,fun i => V i x))
    (hv : ∀ i, DifferentiableAt ℝ (V i) x) (a : E) :
    fderiv ℝ (fun y => T (y,fun i => V i y)) x a =
      fderiv ℝ T (x,fun i => V i x) (a,fun i => fderiv ℝ (V i) x a) := by
  have hh := hasFDerivAt_pi.mpr fun i => (hv i).hasFDerivAt
  have hm := (hasFDerivAt_id x (𝕜:=ℝ)).prodMk hh
  have he := hd.hasFDerivAt.comp (f:=fun y => (y,fun i => V i y)) x hm
  exact DFunLike.congr_fun he.fderiv a

end Geometry.Tensor
end
end PolarHeat
