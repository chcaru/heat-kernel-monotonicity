/-
All evaluations and tangent slopes at the perpendicular B3 foot in the frame used for the edge.
-/
import PolarHeat.NineMultiplicity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff

variable {i j : Fin 9} (h : Data (n := 2) r 2 0 1 f R L)

def nineValue : Fin 9 → ℝ := ![2/3,1/3,1/3,1/3,1,1/3,1,0,2/3]
def nineSlope : Fin 9 → ℝ := ![-1,1,1,-2,0,-2,0,0,2]

include h in
lemma Data.nine_foot (i : Fin 9) :
    ⟪nine r f i,point f 1 2⟫ = nineValue i ∧
    ⟪nine r f i,direction f 1 2⟫ = nineSlope i := by
  fin_cases i <;> norm_num [nine,nineValue,nineSlope,direction,point,inner_add_left,inner_sub_left,
    inner_add_right,inner_neg_right,real_inner_smul_right,h.dual,inner_neg_left,
    show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,
    show (1:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 1 by decide]

end
end PolarHeat.ClassicalType
