/-
The candidate bases. The number attached to an edge is the ratio of squared lengths.
-/
import PolarHeat.EdgeMultiplicities

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

/-- A path with n edges in the base, indexed inclusively from 0 to n. -/
structure Chain (R : ι → Factor V) (q : V) (n : ℕ) (v : ℕ → V) : Prop where
  vertex : ∀ i ≤ n, v i ∈ base R q
  skip : ∀ i j, i+1 < j → j ≤ n → ⟪v i,v j⟫ = 0

def Exhausts (R : ι → Factor V) (q : V) (n : ℕ) (v : ℕ → V) :=
  ∀ x ∈ base R q, ∃ i ≤ n, v i = x

structure Plain (R : ι → Factor V) (q : V) (n : ℕ) (v : ℕ → V) : Prop extends Chain R q n v where
  unit : ∀ i < n, Bond (v i) (v (i+1)) 1

structure Prong (R : ι → Factor V) (q : V) (m l : ℕ) (v : ℕ → V) (b : V) : Prop
    extends Plain R q (m+l) v where
  extra : b ∈ base R q
  touch : Bond b (v m) 1
  away : ∀ i ≤ m+l, i ≠ m → ⟪b,v i⟫ = 0
  full : ∀ x ∈ base R q, x = b ∨ ∃ i ≤ m+l, v i = x

def Edge (x y : V) (t : ℝ) := Bond x y t ∨ Bond y x t

inductive Plan (R : ι → Factor V) (q : V) : Prop
  | line (a : V) (ha : a ∈ base R q) (full : ∀ x ∈ base R q, x = a)
  | simple {n v} (h : Plain R q n v) (pos : 0 < n) (full : Exhausts R q n v)
  | double {n v} (h : Chain R q n v) (pos : 0 < n) (full : Exhausts R q n v)
      (edge : Edge (v 0) (v 1) 2) (unit : ∀ i, 0 < i → i < n → Bond (v i) (v (i+1)) 1)
  | triple {v} (h : Chain R q 1 v) (full : Exhausts R q 1 v) (edge : Edge (v 0) (v 1) 3)
  | middle {v} (h : Chain R q 3 v) (full : Exhausts R q 3 v)
      (left : Bond (v 0) (v 1) 1) (edge : Edge (v 1) (v 2) 2) (right : Bond (v 2) (v 3) 1)
  | classical {l v b} (h : Prong R q 1 l v b) (pos : 0 < l)
  | exceptional {l v b} (h : Prong R q 2 l v b) (lo : 2 ≤ l) (hi : l ≤ 4)

end
end PolarHeat.Dynkin
