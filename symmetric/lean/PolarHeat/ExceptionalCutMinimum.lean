/-
Comparison with a dominant outside period gives the sharp minimum.
-/
import PolarHeat.ExceptionalCutCoset
import PolarHeat.DominantOutside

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

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

lemma Frame.min_weight (h : Frame r a w) (p : Central r a L (lattice a)) (i : Fin n)
    (hg : ∀ i j, 0 ≤ ⟪w i,w j⟫) (hl : r < ‖w i‖^2) (hu : ‖w i‖^2 < 2*r)
    (hm : ∀ j, ‖w i‖^2 ≤ ‖w j‖^2) (hi : w i ∈ L) :
    Outside L (lattice a) (w i) := by
  have hn := h.outside_weight i hl hu
  have he : L ≠ lattice a := fun e => hn (e ▸ hi)
  obtain ⟨z,hz,hb⟩ := dominant h p he
  have hh : ∃ j, label r a z j ≠ 0 := by
    by_contra! he
    exact hz.nonzero (h.vanish he)
  obtain ⟨j,hj⟩ := hh
  have hv := h.compare hg (fun j => by rcases hb j with e|e <;> simp [e])
    ((hb j).resolve_left hj)
  exact ⟨p.sub,hi,hn,fun _ hx hn => (hm j).trans (hv.trans (hz.minimal _ hx hn))⟩

end
end PolarHeat.Exceptional
