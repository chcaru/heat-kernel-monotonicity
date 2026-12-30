/-
Highest root, adjoint node and comparisons on the integral columns of the E tables.
-/
import PolarHeat.ExceptionalColumns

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

def node : {n : ℕ} → ESeries n → Fin n
  | _,.six => 1
  | _,.seven => 0
  | _,.eight => 7

structure Prices (T : Table n) (j : Fin n) : Prop where
  marks : ∀ i, 0 < T.θ i
  bound : ∀ l ∈ T.roots, ∀ i, l i ≤ T.θ i
  root : ∀ i, T.M j i = T.δ * T.θ i
  diag : T.M j j = 2*T.δ
  more : T.M j j < 2*T.M T.first T.first
  slope : column T.roots j ≤ 2*column T.roots T.first
  lower : ∀ i, T.allowed i → T.M j j ≤ T.M i i ∧ column T.roots j ≤ column T.roots i
  strict : ∀ i, T.allowed i → T.M i i = T.M j j → i = j

set_option maxHeartbeats 3000000 in
theorem prices (t : ESeries n) : t.table.Prices (node t) := by
  cases t <;> constructor <;> decide +kernel

theorem admitted (h : T.Prices j) : T.allowed j := ⟨_,h.root _⟩

end Table

end
end PolarHeat.Exceptional
