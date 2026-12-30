/-
All E-series fundamental energies, allowing arbitrary scale and including zero multiplicity.
-/
import PolarHeat.ExceptionalInverse
import PolarHeat.ExceptionalHighest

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

def Table.price (T : Table n) (m : ℝ) (i) :=
  (T.M i i:ℝ)/T.δ + m*((column T.roots i:ℝ)/2)

theorem price_sum (hb : T.Balanced) (ht : T.Checked) (i) :
    T.price m i = gram T i i + m * ∑ j,gram T i j := by
  have he := congrArg (Int.cast : ℤ → ℝ) (hb i)
  rw [Table.row_sum,Int.cast_mul,Int.cast_mul, Int.cast_ofNat,Int.cast_sum] at he
  have hd : 0 < (T.δ:ℝ) := by exact_mod_cast ht.δpos
  simp only [Table.price,gram,Matrix.of_apply,← sum_div]
  have e : (column T.roots i:ℝ)/2 = (∑ j,(T.M i j:ℝ))/T.δ := by
    field_simp
    linarith
  rw [e]

theorem Setup.price (h : Setup T r m a R) (i) :
    r * energy R (fundamental T r a i) = T.price m i := by
  have hz := h.gram i i
  rw [real_inner_self_eq_norm_sq] at hz
  rw [split_energy,hz,fundamental,h.base.cost h.table.orbits.positives h.rows,Table.price]
  have hp := h.diag.pos
  have hd : 0 < (T.δ:ℝ) := by exact_mod_cast h.table.checked.δpos
  field_simp

theorem Diagram.setup (g : Diagram r a) (u : Restricted r m a R) (t : ESeries n) :
    Setup t.table r m a R :=
  ⟨t.certified,best t,g,u.positive.le,g.rows u t.certified.checked t.certified.orbits⟩

end
end PolarHeat.Exceptional
