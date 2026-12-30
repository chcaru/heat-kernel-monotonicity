/-
Find a dominant representative using only the chosen simple directions.
-/
import PolarHeat.ExceptionalOrbit
import PolarHeat.ExceptionalAdjoint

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

omit [Fintype ι] in
theorem representative (c : Certified T) (x : V) :
    ∃ y ∈ orbit R x, ∀ i,0 ≤ mark a y i := by
  obtain ⟨y,hy,hm⟩ := (Set.finite_range (fun k : group R => k.val x)).isCompact.exists_isMaxOn
    (show (orbit R x).Nonempty from ⟨x,orbit_self R x⟩)
    (f := fun v => ⟪v,∑ i,weights T a i⟫) (by fun_prop)
  refine ⟨y,hy,fun i => ?_⟩
  have hh : ⟪Harmonic.reflect (a i) y,∑ j,weights T a j⟫ ≤ ⟪y,∑ j,weights T a j⟫ :=
    hm (orbit_step ⟨_,g.simple h i⟩ hy)
  rw [as_reflection g,reflection,inner_sub_left,real_inner_smul_left,
    (g.frame c.checked c.orbits).weight_sum,div_mul_cancel₀ _ g.pos.ne',real_inner_comm y] at hh
  unfold mark
  linarith

omit [Fintype ι] [Finite (group R)] g h in
theorem nonzero (hx : x ≠ 0) (hy : y ∈ orbit R x) : y ≠ 0 := by
  obtain ⟨k,rfl⟩ := hy
  exact (map_ne_zero_iff k.val k.val.injective).mpr hx

end Diagram

end
end PolarHeat.Exceptional
