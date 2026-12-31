/-
A convenient test for multilinearity on tuples in a fixed vector space.
-/
import PolarHeat.HorizontalDerivative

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

def Slots (T : (Fin n → E) → ℝ) :=
  ∀ (v : Fin n → E) (i : Fin n) (a b : E) (r : ℝ),
    T (update v i (a + r • b)) = T (update v i a) + r * T (update v i b)

namespace Slots
variable {T : (Fin n → E) → ℝ}

def multilinear (h : Slots T) : MultilinearMap ℝ (fun _ : Fin n => E) ℝ where
  toFun := T
  map_update_add' := by
    intro d v i a b
    rw [Subsingleton.elim d (instDecidableEqFin n)]
    simpa using h v i a b 1
  map_update_smul' := by
    intro d v i r b
    rw [Subsingleton.elim d (instDecidableEqFin n)]
    have hz := h v i 0 0 1
    simp at hz
    simpa [hz,smul_eq_mul] using h v i 0 b r

end Slots

end Geometry.Tensor
end
end PolarHeat
