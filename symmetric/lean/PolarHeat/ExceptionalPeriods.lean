/-
Coweights are exactly the points with integral simple-root labels.
-/
import PolarHeat.ExceptionalResidues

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

def maximal (T : Table n) (a : Fin n → V) := lattice (weights T a)

theorem weight_mem (T : Table n) (a : Fin n → V) (i) : weights T a i ∈ maximal T a :=
  Submodule.subset_span (Set.mem_range_self i)

theorem Frame.maximal_iff (h : Frame r a (weights T a)) :
    x ∈ maximal T a ↔ ∀ i, ∃ b : ℤ, label r a x i = b := by
  constructor
  · intro hx i
    refine TypeA.integral_span ?_ hx
    rintro _ ⟨j,rfl⟩
    exact ⟨if i = j then 1 else 0,by rw [← label,h.dual];simp⟩
  intro he
  rw [h.expand x]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨b,hb⟩ := he i
  rw [hb,Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ b (weight_mem _ _ _)

theorem Frame.upper (h : Frame r a (weights T a)) (p : Central r a L Q) :
    L ≤ maximal T a := fun _ hz => h.maximal_iff.mpr (p.integer _ hz)

theorem Diagram.maximal_form (h : Diagram r a) (c : Certified T) :
    Central r a (maximal T a) (lattice a) := by
  have f := h.frame c.checked c.orbits
  exact ⟨f.upper h.base_central,h.base_central.axis,fun _ hz => f.maximal_iff.mp hz⟩

end
end PolarHeat.Exceptional
