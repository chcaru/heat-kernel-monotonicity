/-
Integer congruences for the weight lattice modulo the simple-root lattice.
-/
import PolarHeat.ExceptionalBand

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

namespace Table

structure Residues (T : Table n) : Prop where
  order : T.δ = 1 ∨ T.δ = 2 ∨ T.δ = 3
  generator : T.δ ∣ T.M T.first T.first - 1
  factor : ∀ i j, T.δ ∣ T.M i j - T.M i T.first * T.M T.first j
  symmetry : ∀ i j,T.M i j = T.M j i

theorem residues (t : ESeries n) : t.table.Residues := by
  cases t <;> constructor <;> decide +kernel

def allowed (T : Table n) (i : Fin n) := T.δ ∣ T.M i T.first

instance (T : Table n) (i : Fin n) : Decidable (allowed T i) := by
  unfold allowed; infer_instance

theorem columns_six : ∀ i, E6.allowed i ↔ i = 1 ∨ i = 3 := by decide +kernel

theorem columns_seven : ∀ i, E7.allowed i ↔ i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 5 := by decide +kernel

theorem columns_eight : ∀ i, E8.allowed i := by decide +kernel

theorem allowed_iff (h : T.Residues) (i : Fin n) :
    T.allowed i ↔ ∀ j, T.δ ∣ T.M i j := by
  refine ⟨fun hi j => ?_,fun hj => hj T.first⟩
  exact (dvd_sub_left (dvd_mul_of_dvd_left hi (T.M T.first j))).mp (h.factor i j)

end Table

end
end PolarHeat.Exceptional
