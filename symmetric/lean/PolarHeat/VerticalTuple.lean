/-
All vertical directions split into the sum over argument slots.
-/
import PolarHeat.VerticalSlot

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

theorem vertical (hd : DifferentiableAt ℝ T (x,v)) (h : Slots (fun w => T (x,w)))
    (w : Fin n → E) :
    fderiv ℝ T (x,v) (0,w) = ∑ i, T (x,update v i (w i)) := by
  have he : ((0,w) : Args E n) = ∑ i, ((0,Pi.single i (w i)) : Args E n) := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp
    · rw [Prod.snd_sum]
      exact (univ_sum_single w).symm
  rw [he,map_sum]
  exact sum_congr rfl fun i _ => vertical_slot hd h i (w i)

end Geometry.Tensor
end
end PolarHeat
