/-
A real linear functional has the same squared norm in every orthonormal basis.
-/
import PolarHeat.LinearTensorSlots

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

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem double_sum (L : E →ₗ[ℝ] ℝ) (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ E) :
    ∑ i, L (a i)^2 = ∑ i, ∑ j, L (a i) * (⟪b j,a i⟫ * L (b j)) := by
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,sq]
  have hh := congrArg L (b.sum_repr' (a i))
  rw [map_sum] at hh
  simp only [map_smul,smul_eq_mul] at hh
  rw [hh]

theorem basis_pair (L : E →ₗ[ℝ] ℝ) (a : OrthonormalBasis ι ℝ E) (b : OrthonormalBasis κ ℝ E) :
    ∑ i, L (a i)^2 = ∑ j, L (b j)^2 := by
  rw [double_sum L a b,double_sum L b a,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  ring

end Geometry.Tensor
end
end PolarHeat
