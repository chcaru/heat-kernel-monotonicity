/-
All minimizing frequencies for coroot periods are in the listed orbit or its negative.
-/
import PolarHeat.ExceptionalRootMinimum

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

omit [Fintype ι] in
lemma opposite (hx : x ∈ orbit R y) : -x ∈ orbit R (-y) := by
  obtain ⟨g,rfl⟩ := hx
  exact ⟨g,map_neg g.val _⟩

theorem Diagram.minimizers [Finite (group R)] (g : Diagram r a) (h : Restricted r m a R)
    (t : ESeries n) (p : CentralForm R (lattice a)) (w : Weyl R)
    (hx : integerOn (lattice a) x) (hn : x ≠ 0)
    (he : energy R x ≤ least t.table r a R) :
    x ∈ orbit R (fundamental t.table r a t.table.first) ∨
      -x ∈ orbit R (fundamental t.table r a t.table.first) := by
  obtain ⟨v,hv,hd⟩ := g.representative h t.certified x
  have b := g.setup h t
  rcases b.dominant (orbit_integral p hx hv)
    (nonzero hn hv) hd ((orbit_energy w hv).trans_le he) with e|e
  · exact .inl (e ▸ orbit_rev hv)
  right
  have hx' : -fundamental t.table r a t.table.second ∈
      orbit R (fundamental t.table r a t.table.first) := by
    rw [← g.first_orbit h t.certified, band]
    exact List.mem_map.mpr ⟨_,b.min.second,by rw [frequency_neg,frequency_initial]⟩
  exact orbit_trans hx' (opposite (e ▸ orbit_rev hv))

omit [Fintype ι] in
theorem negative_alternative [Finite (group R)] (x : V) :
    (∀ v ∈ orbitSet R x,-v ∈ orbitSet R x) ∨ (∀ v ∈ orbitSet R x,-v ∉ orbitSet R x) := by
  simp_rw [in_orbit]
  by_cases h : -x ∈ orbit R x
  · exact .inl fun _ hv => orbit_trans h (opposite hv)
  exact .inr fun v hv he => h (orbit_trans he (opposite (orbit_rev hv)))

end
end PolarHeat.Exceptional
