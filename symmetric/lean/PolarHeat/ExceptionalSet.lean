/-
Exact cardinalities and NoDup conversions for the first and root orbits.
-/
import PolarHeat.ExceptionalOrbit
import PolarHeat.ExceptionalPrices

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

namespace Diagram
variable (g : Diagram r a) (h : Restricted r m a R)
include g h

variable [Finite (group R)]

open scoped Classical

omit [Fintype ι] in
theorem first_set (t : ESeries n) :
    orbitSet R (fundamental t.table r a t.table.first) = (band t.table r a).toFinset := by
  ext v
  rw [in_orbit,List.mem_toFinset,g.first_orbit h t.certified]

omit [Fintype ι] in
theorem root_set (t : ESeries n) :
    orbitSet R (axisVec r a t.table.θ) =
      ((full t.table.roots).map (axisVec r a)).toFinset := by
  ext v
  rw [in_orbit,List.mem_toFinset,g.root_orbit h t.certified]

theorem sizes (t : ESeries n) :
    (orbitSet R (fundamental t.table r a t.table.first)).card = t.table.waves.length ∧
    (orbitSet R (axisVec r a t.table.θ)).card = (full t.table.roots).length := by
  have p := g.setup h t
  have hn := t.certified.orbits.roots.once.map p.base.injective
  rw [g.first_set h,g.root_set h,List.toFinset_card_of_nodup p.nodup,
    List.toFinset_card_of_nodup hn,band,List.length_map,List.length_map]
  exact ⟨rfl,rfl⟩

omit [Fintype ι] [Finite (group R)] g h in
theorem counts :
    E6.waves.length = 27 ∧ E7.waves.length = 56 ∧ E8.waves.length = 240 ∧
      (full E6.roots).length = 72 ∧ (full E7.roots).length = 126 ∧
      (full E8.roots).length = 240 := by decide +kernel

end Diagram

end
end PolarHeat.Exceptional
