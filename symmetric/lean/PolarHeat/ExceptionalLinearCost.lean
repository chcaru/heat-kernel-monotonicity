/-
The absolute-value contribution to the energy is additive on a closed Weyl chamber.
-/
import PolarHeat.ExceptionalIntegralPrice

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Setup
variable (h : Setup T r m a R)
include h

theorem positive_pairing (hx : ∀ j,0 ≤ mark a x j) (hl : l ∈ T.roots) :
    0 ≤ ⟪x,rescale r (combine a l)⟫ := by
  rw [rescale,real_inner_smul_right,combine,inner_sum]
  refine mul_nonneg (inv_nonneg.mpr h.diag.pos.le) (sum_nonneg fun i _ => ?_)
  rw [real_inner_smul_right]
  exact mul_nonneg (by exact_mod_cast h.table.orbits.positives l hl i) (hx i)

theorem additive (hx : ∀ j, 0 ≤ mark a x j) (hy : ∀ j, 0 ≤ mark a y j) :
    linearCost R (x+y) = linearCost R x + linearCost R y := by
  have h₀ (v : V) : linearCost R v =
      m*(T.roots.map fun l => |⟪v,rescale r (combine a l)⟫|).sum := h.rows (fun u => |⟪v,u⟫|) (fun _ => by simp)
  rw [h₀,h₀,h₀,← mul_add,← List.sum_map_add]
  congr 2
  refine List.map_congr_left fun l hl => ?_
  rw [inner_add_left,abs_of_nonneg (h.positive_pairing hx hl),
    abs_of_nonneg (h.positive_pairing hy hl),
    abs_of_nonneg (add_nonneg (h.positive_pairing hx hl) (h.positive_pairing hy hl))]

end Setup

end
end PolarHeat.Exceptional
