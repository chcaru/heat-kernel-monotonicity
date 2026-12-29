/-
Type A of rank at least three. Arithmetic test for the sole allowed
central subgroup and the alternative contact obstruction.
-/
import PolarHeat.FullA
import PolarHeat.TypeASlope
import PolarHeat.SingularTest

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


/-- In the cyclic quotient of order n, this asks for a subgroup
containing the class of 2 but not the class of 1, with n = 4. -/
def Listed (e : Fin n → V) (L : Submodule ℤ V) : Prop :=
  n = 4 ∧ L ≠ weights e ∧ ∃ i j, i ≠ j ∧ e i + e j ∈ L

theorem Data.positive (d : Data r m e R L) (hs : ∀ i, (R i).a ≠ 0)
    (hl : Listed e L) : PositiveForm R L := by
  obtain ⟨rfl,hn,i,j,_,hp⟩ := hl
  exact d.positive_pair hs (even_form d.lo d.hi hn hp 0)

variable [FiniteDimensional ℝ V] [DiscreteTopology L] {G : ℝ → V → ℝ}

theorem Data.alternative (d : Data r m e R L) (c : CentralTests R L (coroots e))
    (hl : ¬Listed e L) : L = coroots e := by
  rcases d.options c with h | h | ⟨h,hs⟩
  · exact h
  · exact (d.not_full c h).elim
  exact (hl ⟨h,d.not_full c,hs⟩).elim

def Edge (e : Fin n → V) (R : ι → Factor V) (G : ℝ → V → ℝ) :=
  ∃ i j, i ≠ j ∧ Face.LocalModel R G (point e i j) (direction e j)

theorem Data.finite (d : Data r m e R L) (c : CentralTests R L (coroots e))
    (hl : ¬Listed e L) (hk : RegularKernel L G) (hm : L = coroots e → Edge e R G) :
    (good L G).Finite := by
  obtain rfl := d.alternative c hl
  obtain ⟨i,j,hij,hs⟩ := hm rfl
  exact (d.foot hij).finite hk (hs.first (d.foot_sign hij).ne)
end
end PolarHeat.TypeA
