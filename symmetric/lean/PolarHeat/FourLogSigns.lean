/-
Logarithmic Hessian signs for each separate list of twelve positive roots in rank four.
-/
import PolarHeat.SimplexSigns
import PolarHeat.FourOrder

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

open PDE.Four
variable {r : ℝ} {w : V}

def fourShort (A B C D : V) :=
  ![A-B,A+B,A-C,A+C,A-D,A+D,B-C,B+C,B-D,B+D,C-D,C+D]

def fourLong (A B C D : V) :=
  ![(2:ℝ) • A,(2:ℝ) • B,(2:ℝ) • C,(2:ℝ) • D,
    A-(B+C+D),A+(B+C+D),A-(C+D-B),A+(C+D-B),A-(B+D-C),A+(B+D-C),A-(B+C-D),A+(B+C-D)]

set_option maxHeartbeats 740000 in
lemma four_lists (A B C D : V) :
    ListData (units (fourShort A B C D)) A B C D ∧
    ListData (units (fourLong A B C D)) A B C D := by
  refine ⟨⟨1,0,one_pos.le,le_rfl,?_⟩,⟨0,1,le_rfl,one_pos.le,?_⟩⟩ <;>
    intro g _ <;> simp [mass,units,Fin.sum_univ_succ,fourShort,fourLong,
      short,long,PDE.pair,add_assoc]

theorem four_signs [FiniteDimensional ℝ V] (hf : Quad r u v w z) (hs : space (axes u v w z) = ⊤) :
    JacobianSigns (axes u v w z)
      (unitJac (fourShort (rescale r u) (rescale r v) (rescale r w) (rescale r z))) ∧
    JacobianSigns (axes u v w z)
      (unitJac (fourLong (rescale r u) (rescale r v) (rescale r w) (rescale r z))) :=
  ⟨panel_units _ (hf.tests hs (four_lists _ _ _ _).1),
    panel_units _ (hf.tests hs (four_lists _ _ _ _).2)⟩

end
end PolarHeat.Harmonic
