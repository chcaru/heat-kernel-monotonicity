/-
The integer reflection lists map onto the actual Weyl orbits with no omitted vectors.
-/
import PolarHeat.ExceptionalSimpleAction
import PolarHeat.DistinctOrbit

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

omit [Fintype ι] in
theorem enumeration (hb : Enumerates B u) (δ : ℤ) (x : V) :
    x ∈ B.map (frequency r a δ) ↔ x ∈ orbit R (frequency r a δ u) := by
  constructor
  · intro hx
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
    have he := (hb.iff l).mp hl
    clear hl hx
    induction he with
    | start => exact orbit_self _ _
    | step _ i ih =>
      rw [← push_frequency g]
      exact orbit_step ⟨_,g.simple h i⟩ ih
  intro hx
  apply g.closed h (P := fun v => v ∈ B.map (frequency r a δ)) ?_
    (List.mem_map.mpr ⟨_,hb.contains,rfl⟩) hx
  intro i v hv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨_,hb.stable l hl i,(push_frequency g ..).symm⟩

omit [Fintype ι] in
theorem first_orbit (c : Certified T) (x : V) :
    x ∈ band T r a ↔ x ∈ orbit R (fundamental T r a T.first) := by
  rw [band,g.enumeration h c.orbits.first,frequency_initial]

omit [Fintype ι] in
theorem root_orbit (c : Certified T) (x : V) :
    x ∈ (full T.roots).map (axisVec r a) ↔ x ∈ orbit R (axisVec r a T.θ) := by
  have he : frequency r a 1 = axisVec r a := by ext l; simp [frequency,axisVec]
  simpa only [he] using (g.enumeration h c.orbits.roots 1 x)

end Diagram

end
end PolarHeat.Exceptional
