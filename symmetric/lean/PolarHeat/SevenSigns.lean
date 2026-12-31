/-
Bimultiplicative signs on the root lattice. Negating either argument leaves the sign unchanged.
-/
import PolarHeat.SevenTriangular
import PolarHeat.SevenPairings

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Seven
noncomputable section

open Exceptional
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a : Fin 7 → V} {x y z u v : V} {i j : Fin 7}

def eps (a : Fin 7 → V) (x y : V) := (-1 : ℝ) ^ pairing (row a x) (row a y)

lemma eps_square (a : Fin 7 → V) (x y : V) : eps a x y * eps a x y = 1 := by
  rw [eps,← mul_zpow,neg_one_mul,neg_neg,_root_.one_zpow]

lemma eps_ne (a : Fin 7 → V) (x y : V) : eps a x y ≠ 0 :=
  left_ne_zero_of_mul_eq_one (eps_square a x y)

variable (g : Diagram 1 a)
include g

lemma eps_add_left (hx : x ∈ lattice a) (hy : y ∈ lattice a) (z) :
    eps a (x+y) z = eps a x z * eps a y z := by
  simp only [eps,row_add g hx hy,pairing_add_left,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]

lemma eps_add_right (hy : y ∈ lattice a) (hz : z ∈ lattice a) (x) :
    eps a x (y+z) = eps a x y * eps a x z := by
  simp only [eps,row_add g hy hz,pairing_add_right,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]

lemma eps_neg_left (hx : x ∈ lattice a) (y) : eps a (-x) y = eps a x y := by
  rw [eps,eps,row_neg g hx,pairing_neg_left,_root_.zpow_neg,← _root_.inv_zpow,_root_.inv_neg,_root_.inv_one]

lemma eps_neg_right (hy : y ∈ lattice a) (x) : eps a x (-y) = eps a x y := by
  rw [eps,eps,row_neg g hy,pairing_neg_right,_root_.zpow_neg,← _root_.inv_zpow,_root_.inv_neg,_root_.inv_one]

end
end PolarHeat.Seven
