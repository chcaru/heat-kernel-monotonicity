/-
Recover integral coefficients on the simple-root lattice by pairing with the dual frame.
-/
import PolarHeat.SevenIntegrality

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

def row (a : Fin 7 → V) (x : V) : Row 7 := fun i => ⌊⟪x,weights E7 a i⟫⌋

lemma lattice_row (hx : x ∈ lattice a) : ∃ l, combine a l = x := by
  obtain ⟨l,h⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  exact ⟨l,by simpa only [combine,Int.cast_smul_eq_zsmul ℝ]⟩

lemma read_row (g : Diagram 1 a) (l) : row a (combine a l) = l := by
  funext i
  simp only [row,(g.frame checked7 orbits7).combination,mul_one,Int.floor_intCast]

lemma row_value (g : Diagram 1 a) (hx : x ∈ lattice a) (i) :
    ⟪x,weights E7 a i⟫ = (row a x i : ℝ) := by
  obtain ⟨l,rfl⟩ := lattice_row hx
  rw [read_row g,(g.frame checked7 orbits7).combination,mul_one]

lemma row_add (g : Diagram 1 a) (hx : x ∈ lattice a) (hy : y ∈ lattice a) :
    row a (x+y) = row a x + row a y := by
  funext i
  have h := row_value g ((lattice a).add_mem hx hy) i
  rw [inner_add_left,row_value g hx,row_value g hy] at h
  rw [Pi.add_apply]
  exact_mod_cast h.symm

lemma row_neg (g : Diagram 1 a) (hx : x ∈ lattice a) :
    row a (-x) = - row a x := by
  funext i
  have h := row_value g ((lattice a).neg_mem hx) i
  rw [inner_neg_left,row_value g hx] at h
  rw [Pi.neg_apply]
  exact_mod_cast h.symm

end
end PolarHeat.Seven
