/-
Kernel check of 24 roots up to sign and two weight groups in F4.
-/
import PolarHeat.CheckedOrbits

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

namespace F4

def metric : Row 4 := ![1,1,1,1]
def level : Row 4 := ![8,3,2,1]
def shortTop : Row 4 := ![1,1,0,0]
def longTop : Row 4 := ![2,0,0,0]
def simples : List (Row 4) := [![1,-1,-1,-1],![0,0,0,2],![0,0,1,-1],![0,1,-1,0] ]
def short : List (Row 4) := [![1,-1,0,0],![1,1,0,0],![1,0,-1,0],![1,0,1,0],![1,0,0,-1],![1,0,0,1],![0,1,-1,0],![0,1,1,0],![0,1,0,-1],![0,1,0,1],![0,0,1,-1],![0,0,1,1] ]
def long : List (Row 4) := [![2,0,0,0],![0,2,0,0],![0,0,2,0],![0,0,0,2],![1,-1,-1,-1],![1,1,1,1],![1,1,-1,-1],![1,-1,1,1],![1,-1,1,-1],![1,1,-1,1],![1,-1,-1,1],![1,1,1,-1] ]

set_option maxHeartbeats 1200000 in
theorem verified : Checked metric level shortTop longTop simples short long := by
  constructor <;> decide +kernel

end F4
end Grid

end
end PolarHeat.Dynkin
