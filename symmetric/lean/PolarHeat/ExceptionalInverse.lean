/-
Compute the three Cartan determinants and identify the real inverse with the tabulated fractions.
-/
import PolarHeat.CartanRecurrence
import PolarHeat.ExceptionalDual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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

open Matrix

theorem det_table (t : ESeries n) : (matrix n).det = t.table.δ := by
  cases t
  · exact determinant 3
  · exact determinant 4
  exact determinant 5

def gram (T : Table n) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => (T.M i j:ℝ)/T.δ

theorem inverse (t : ESeries n) :
    ((matrix n).map (Int.cast : ℤ → ℝ))⁻¹ = gram t.table := by
  apply Matrix.inv_eq_right_inv
  ext i j
  have ht := (Table.residues t).symmetry
  have hu := congrArg (Int.cast : ℤ → ℝ) (t.certified.orbits.dual j i)
  rw [dynkin_eq,Int.cast_sum] at hu
  have hd : (t.table.δ:ℝ) ≠ 0 := by exact_mod_cast t.certified.checked.δpos.ne'
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [matrix,Matrix.map_apply,gram,of_apply,← mul_div_assoc,← sum_div]
  rw [div_eq_iff hd]
  conv_lhs =>
    enter [2,k]
    rw [ht k j,← Int.cast_mul]
  rw [hu]
  split <;> simp

end
end PolarHeat.Exceptional
