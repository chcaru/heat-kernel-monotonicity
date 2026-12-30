/-
Logarithmic Hessian signs for the separate triples of positive roots in the hexagonal alcove.
-/
import PolarHeat.SimplexSigns
import PolarHeat.HexOrder

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {r : ℝ} {A B : V}

def hexShort (A B : V) := ![(2:ℝ) • B,A-B,A+B]
def hexLong (A B : V) := ![(2:ℝ) • A,A-(3:ℝ) • B,A+(3:ℝ) • B]

lemma hex_lists (A B : V) :
    HexList (units (hexShort A B)) A B ∧ HexList (units (hexLong A B)) A B := by
  refine ⟨⟨1,0,one_pos.le,le_rfl,?_⟩,⟨0,1,le_rfl,one_pos.le,?_⟩⟩ <;>
    intro g _ <;> simp [mass,units,Fin.sum_univ_succ,hexShort,hexLong,
      shortHex,longHex,PDE.pair]

theorem hex_signs [FiniteDimensional ℝ V] (hf : HexFrame r u v) (hs : space ![u,v] = ⊤) :
    JacobianSigns ![u,v] (unitJac (hexShort (rescale r u) (rescale (3*r) v))) ∧
    JacobianSigns ![u,v] (unitJac (hexLong (rescale r u) (rescale (3*r) v))) :=
  ⟨panel_units _ (hf.tests hs (hex_lists _ _).1),panel_units _ (hf.tests hs (hex_lists _ _).2)⟩

end
end PolarHeat.Harmonic
