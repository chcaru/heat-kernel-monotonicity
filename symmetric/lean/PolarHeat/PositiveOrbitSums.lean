/-
Finite nonnegative sums of orbit averages and their evaluation against real tests.
-/
import PolarHeat.OrbitTriangular

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

variable {S : Set V} {A B C D : Functional V}

/-- A finite linear combination of orbit averages with nonnegative real coefficients. -/
inductive PositiveSum (R : ι → Factor V) [Fintype (group R)] (S : Set V) :
    Functional V → Prop
  | zero : PositiveSum R S 0
  | basic {u : V} (hu : u ∈ S) : PositiveSum R S (average R u)
  | add {A B : Functional V} (ha : PositiveSum R S A) (hb : PositiveSum R S B) :
      PositiveSum R S (A+B)
  | scale {A : Functional V} (t : ℝ) (ht : 0 ≤ t) (ha : PositiveSum R S A) :
      PositiveSum R S (t • A)

namespace PositiveSum

theorem sum {J : Type} (s : Finset J) (F : J → Functional V)
    (h : ∀ j ∈ s, PositiveSum R S (F j)) : PositiveSum R S (∑ j ∈ s, F j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty];exact zero
  | @insert j s hj ih =>
    rw [sum_insert hj]
    exact add (h _ (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem mono {T : Set V} (h : PositiveSum R S A) (ht : S ⊆ T) : PositiveSum R T A := by
  induction h with
  | zero => exact zero
  | basic hx => exact basic (ht hx)
  | add _ _ a b => exact add a b
  | scale t ht _ a => exact scale t ht a

theorem nonneg (h : PositiveSum R S A) (hg : ∀ x ∈ S, 0 ≤ average R x g) :
    0 ≤ A g := by
  induction h with
  | zero => exact le_rfl
  | basic hx => exact hg _ hx
  | add _ _ a b => exact add_nonneg a b
  | scale t ht _ a => exact mul_nonneg ht a

lemma on_orbits (h : PositiveSum R S A) (hg : ∀ x ∈ S, average R x g = average R x h') :
    A g = A h' := by
  induction h with
  | zero => rfl
  | basic hx => exact hg _ hx
  | add _ _ a b => exact congrArg₂ (·+·) a b
  | scale t _ _ a => exact congrArg (t * ·) a

end PositiveSum

end
end PolarHeat.Harmonic
