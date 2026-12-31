/-
The signed support of a checked array of integer vectors, without any weights.
-/
import PolarHeat.GridCount

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Grid
open Exceptional
variable {n : ℕ} {u : Fin n → V} {w α β τ : Row n} {ρ : ℝ}
    {B D S T : List (Row n)}

def Labels (X : Set V) (u : Fin n → V) (B : List (Row n)) :=
  ∀ x, x ∈ X ↔ ∃ α ∈ B, x = combine u α ∨ x = -combine u α

theorem either_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a+b ↔ 0 < a ∨ 0 < b := by
  constructor
  · exact fun h => or_iff_not_imp_left.mpr fun e => by linarith
  rintro (h|h) <;> linarith

theorem atoms (x : V) (u : Fin n → V) (B : List (Row n)) :
    0 ≤ total u B (atom x) ∧
    (0 < total u B (atom x) ↔ ∃ α ∈ B, x = combine u α ∨ x = -combine u α) := by
  induction B with
  | nil => simp [total]
  | cons a B ih =>
    have ha : 0 ≤ atom x (combine u a) := by unfold atom; split <;> norm_num
    have hp : 0 < atom x (combine u a) ↔ x = combine u a ∨ x = -combine u a := by
      unfold atom
      split <;> simp_all only [zero_lt_one,lt_self_iff_false]
    change 0 ≤ atom x (combine u a) + total u B (atom x) ∧
      (0 < atom x (combine u a) + total u B (atom x) ↔ _)
    refine ⟨add_nonneg ha ih.1,?_⟩
    rw [either_pos ha ih.1,hp,ih.2]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

end Grid
end
end PolarHeat.Dynkin
