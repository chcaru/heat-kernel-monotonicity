/-
Exact normalized prices for the unrestricted and root-lattice minima.
-/
import PolarHeat.ExceptionalPrices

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

theorem prices6 (m : ℝ) :
    E6.price m 0 = 4/3 + 8*m ∧
    E6.price m 5 = 4/3 + 8*m ∧
    E6.price m 1 = 2 + 11*m := by
  simp only [Table.price,show E6.δ = 3 by rfl,
    show E6.M 0 0 = 4 by decide +kernel,
    show column E6.roots 0 = 16 by decide +kernel,
    show E6.M 5 5 = 4 by decide +kernel,
    show column E6.roots 5 = 16 by decide +kernel,
    show E6.M 1 1 = 6 by decide +kernel,
    show column E6.roots 1 = 22 by decide +kernel]
  norm_num
  ring_nf
  norm_num

theorem prices7 (m : ℝ) :
    E7.price m 6 = 3/2 + 27*m/2 ∧
    E7.price m 0 = 2 + 17*m := by
  simp only [Table.price,show E7.δ = 2 by rfl,
    show E7.M 6 6 = 3 by decide +kernel,
    show column E7.roots 6 = 27 by decide +kernel,
    show E7.M 0 0 = 4 by decide +kernel,
    show column E7.roots 0 = 34 by decide +kernel]
  norm_num
  ring_nf
  norm_num

theorem prices8 (m : ℝ) :
    E8.price m 7 = 2 + 29*m ∧
    E8.price m 7 = 2 + 29*m := by
  simp only [Table.price,show E8.δ = 1 by rfl,
    show E8.M 7 7 = 2 by decide +kernel,
    show column E8.roots 7 = 58 by decide +kernel]
  norm_num
  ring_nf

end
end PolarHeat.Exceptional
