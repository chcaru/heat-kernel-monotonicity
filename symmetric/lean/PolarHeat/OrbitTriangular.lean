/-
The triangular formula on arbitrary frequency tests has an explicit nonnegative lower part.
-/
import PolarHeat.InternalFrequencies

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

theorem orbit_triangular (p : CentralForm R L) (w : Weyl R) (hu : integerOn L u)
    (g : V → ℝ) :
    average R u (fun x => action R x g) =
      energy R u * average R u g +
        ∑ j : Interior R u, coeff R u j * average R (node R u j) g := by
  rw [average_action p w hu]
  simp only [action,average_add]
  congr 1
  · exact average_if fun k => by rw [group.preserves k w,average_moved]
  rw [average_apply,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma,remainder,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [row,Finset.sum_range,← mul_assoc,mul_sum]
  rfl

end
end PolarHeat.Harmonic
