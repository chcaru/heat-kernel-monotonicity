/-
Interchanging the signs in a root product and the diagonal sign at a root.
-/
import PolarHeat.SevenSigns

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

variable (g : Diagram 1 a)
include g

lemma pairing_value (hx : x ∈ lattice a) (hy : y ∈ lattice a) :
    ((pairing (row a x) (row a y) + pairing (row a y) (row a x) : ℤ) : ℝ) = ⟪x,y⟫ := by
  obtain ⟨l,rfl⟩ := lattice_row hx
  obtain ⟨m,rfl⟩ := lattice_row hy
  rw [read_row g,read_row g,pairing_eq g]

lemma eps_self (hx : x ∈ roots a) : eps a x x = -1 := by
  have t := pairing_value g (root_lattice hx) (root_lattice hx)
  rw [Int.cast_add,real_inner_self_eq_norm_sq,root_size g hx] at t
  have h : pairing (row a x) (row a x) = 1 := by
    exact_mod_cast (show (pairing (row a x) (row a x) : ℝ) = 1 by linarith)
  rw [eps,h,_root_.zpow_one]

lemma eps_swap (hx : x ∈ lattice a) (hy : y ∈ lattice a) {b : ℤ} (he : ⟪x,y⟫ = b) :
    eps a x y = (-1:ℝ)^b * eps a y x := by
  have t := (pairing_value g hx hy).trans he
  have e := Int.cast_injective (α := ℝ) t
  rw [← e,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
  change eps a x y = eps a x y * eps a y x * eps a y x
  rw [mul_assoc,eps_square,mul_one]

end
end PolarHeat.Seven
