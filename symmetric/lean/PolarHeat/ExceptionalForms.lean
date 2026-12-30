/-
The fundamental generator has prime order in types E₆ and E₇. No intermediate lattice occurs.
-/
import PolarHeat.ExceptionalDegree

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
variable (h : Diagram r a) (c : Certified T)
include h c

theorem generator (e : T.Residues) (p : Central r a L (lattice a))
    (hn : L ≠ lattice a) : weights T a T.first ∈ L := by
  obtain ⟨z,hz,hq⟩ : ∃ z ∈ L, z ∉ lattice a := by
    by_contra! hall
    exact hn (le_antisymm (fun _ h => hall _ h) p.sub)
  have f := h.frame c.checked c.orbits
  obtain ⟨k,hl,hu,hk⟩ := reduced c.checked e (f.upper p hz)
  have he : k • weights T a T.first ∈ L := by
    simpa using L.sub_mem hz (p.sub hk)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∧ T.δ = 3 from by have := e.order; omega) with a₀|a₁|⟨a₂,hd⟩
  · simp [a₀,hq] at hk
  · simpa [a₁] using he
  have hg : T.δ • weights T a T.first ∈ L := by
    rw [scale_weights c.checked]
    exact p.sub (combine_mem _ _)
  have hv := L.sub_mem hg he
  rwa [← sub_smul,hd,a₂,show (3:ℤ)-2 = 1 by decide,one_smul] at hv

theorem forms (e : T.Residues) (p : Central r a L (lattice a)) :
    L = lattice a ∨ L = maximal T a := by
  refine or_iff_not_imp_left.mpr fun hn => le_antisymm
    ((h.frame c.checked c.orbits).upper p) fun x hx => ?_
  obtain ⟨k,hk⟩ := residue c.checked e hx
  simpa using L.add_mem (p.sub hk) (L.smul_mem k (h.generator c e p hn))

end Diagram

end
end PolarHeat.Exceptional
