/-
Kernel checks of the A2 and G2 weight grids in hexagonal coordinates.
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

namespace A2

def metric : Row 2 := ![3,1]
def level : Row 2 := ![2,1]
def shortTop : Row 2 := ![0,0]
def longTop : Row 2 := ![1,3]
def simples : List (Row 2) := [![2,0],![-1,3] ]
def short : List (Row 2) := [ ]
def long : List (Row 2) := [![2,0],![1,-3],![1,3] ]

theorem verified : Checked metric level shortTop longTop simples short long := by
  constructor <;> decide +kernel

end A2
end Grid

end
end PolarHeat.Dynkin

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

namespace G2

def metric : Row 2 := ![3,1]
def level : Row 2 := ![1,2]
def shortTop : Row 2 := ![0,2]
def longTop : Row 2 := ![1,3]
def simples : List (Row 2) := [![2,0],![-1,1] ]
def short : List (Row 2) := [![0,2],![1,-1],![1,1] ]
def long : List (Row 2) := [![2,0],![1,-3],![1,3] ]

theorem verified : Checked metric level shortTop longTop simples short long := by
  constructor <;> decide +kernel

end G2
end Grid

end
end PolarHeat.Dynkin
