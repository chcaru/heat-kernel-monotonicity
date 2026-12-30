/-
The highest root is active and the point minimizes distance for the maximal period lattice.
-/
import PolarHeat.ExceptionalBisectors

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

namespace Ray
variable {v : Ray n} (f : Frame r a w) (h : v.Valid T)

include h
theorem high (f : Frame r a w) :
    ⟪axisVec r a T.θ,v.point w⟫ = 1 := by
  rw [root v f,h.highest,div_self (show (v.N:ℝ) ≠ 0 by exact_mod_cast h.pos.ne')]

theorem cell [FiniteDimensional ℝ V] [DiscreteTopology (maximal T a)]
    (c : Certified T) (d : Diagram r a) :
    InCell (maximal T a) (v.point (weights T a)) := by
  have fr := d.frame c.checked c.orbits
  apply fr.cell (d.maximal_form c) _ _ (bisectors h c d)
  · intro i j
    rw [d.gram_dual c.checked c.orbits]
    exact (div_pos (mul_pos d.pos (by exact_mod_cast c.checked.positive _ _))
      (by exact_mod_cast c.checked.δpos)).le
  intro i
  rw [label_point fr]
  exact div_nonneg (by exact_mod_cast h.nonneg i) (by exact_mod_cast h.pos.le)

omit h in
def six : Ray 6 := ⟨6,row6 1 2 0 0 0 1⟩
omit h in
def seven : Ray 7 := ⟨8,row7 3 0 0 0 0 0 2⟩

omit h in
theorem valid6 : six.Valid E6 := by constructor <;> decide +kernel
omit h in
theorem valid7 : seven.Valid E7 := by constructor <;> decide +kernel

end Ray

end
end PolarHeat.Exceptional
