/-
Exceptional negative cases. Translate the reflection certificates into a
contact, an early derivative and a nonvanishing moment of the first orbit.
-/
import PolarHeat.DiagramMass
import PolarHeat.SingularTest

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}


variable [FiniteDimensional ℝ V] [DiscreteTopology L] {G : ℝ → V → ℝ}

namespace Certified
variable (c : Certified T) (d : Diagram r a) (h : Restricted r m a R)
    (p : Central r a L (lattice a))
include c d

omit [FiniteDimensional ℝ V] in
theorem moment_ne :
    moment (T.waves.map (frequency r a T.δ))
      (T.e.point (weights T a)) (T.e.direction (weights T a)) ≠ 0 := by
  have hd : 0 < (T.δ:ℝ) := by exact_mod_cast c.checked.δpos
  rw [(d.frame c.checked c.orbits).long_sum]
  exact mul_ne_zero (inv_ne_zero hd.ne') c.long

include h

omit [FiniteDimensional ℝ V] in
theorem initial_ne : ampSlope R (T.e.point (weights T a)) (T.e.direction (weights T a)) ≠ 0 := by
  have he := (d.frame c.checked c.orbits).short_sum (d.rows h c.checked c.orbits) T.e
  intro hz
  apply mul_ne_zero h.positive.ne' c.short
  rw [← he,hz,mul_zero]

include p

omit h in
theorem contact (hc : CentralTests R L (lattice a)) :
    L = lattice a ∧ Foot L (T.e.point (weights T a)) (T.e.direction (weights T a)) := by
  have hd := d.toData c.checked c.orbits p
  have he := hd.central_only c.checked hc
  subst L
  exact ⟨rfl,hd.foot c.checked⟩

theorem finite (hc : CentralTests R L (lattice a))
    (hk : RegularKernel L G)
    (hm : L = lattice a → Face.LocalModel R G
      (T.e.point (weights T a)) (T.e.direction (weights T a))) :
    (good L G).Finite :=
  (c.contact d p hc).2.finite hk
    ((hm (c.contact d p hc).1).first (c.initial_ne d h))

end Certified
end
end PolarHeat.Exceptional
