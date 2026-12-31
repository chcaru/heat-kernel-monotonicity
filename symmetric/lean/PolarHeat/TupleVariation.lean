/-
Infinitesimal parallel transport of the arguments along a coordinate line.
-/
import PolarHeat.LinearTensorSlots
import PolarHeat.BilinearSymbols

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

variable [FiniteDimensional ℝ E]

def drift (g : E → Form E) (x a : E) (v : Fin n → E) : Args E n :=
  (a,fun j => -coefficients g x a (v j))

theorem drift_linear (a b : E) (r : ℝ) :
    drift g x (a + r • b) v = drift g x a v + r • drift g x b v := by
  refine Prod.ext rfl ?_
  funext i
  change -coefficients g x (a + r • b) (v i) =
    -coefficients g x a (v i) + r • (-coefficients g x b (v i))
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_neg,neg_add]

def along (g : E → Form E) (x a : E) (v : Fin n → E) (t : ℝ) : Args E n :=
  (x,v) + t • drift g x a v

theorem along_eq (a : E) (t : ℝ) :
    along g x a v t =
      (x + t • a,fun j => v j - t • coefficients g x a (v j)) := by
  refine Prod.ext rfl ?_
  funext j
  change v j + t • (-coefficients g x a (v j)) = _
  rw [smul_neg,← sub_eq_add_neg]

end Geometry.Tensor
end
end PolarHeat
