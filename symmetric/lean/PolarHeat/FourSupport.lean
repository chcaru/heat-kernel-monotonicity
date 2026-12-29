/-
Explicit support test for F4 in the D4* coordinates.
-/
import PolarHeat.SignedWeights

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Four

variable {b : Fin 4 → V} {T : V ≃ₗᵢ[ℝ] V} {u v w A B C D : V}


structure FFamily (r s l : ℝ) (b : Fin 4 → V) (R : ι → Factor V) : Prop
    extends Chart (n := 3) r b where
  short : 0 < s
  long : 0 < l
  rows : ∀ g : V → ℝ, Function.Even g →
    mass R g = s * Four.short (rescale r (b 0)) (rescale r (b 1))
        (rescale r (b 2)) (rescale r (b 3)) g +
      l * Four.long (rescale r (b 0)) (rescale r (b 1))
        (rescale r (b 2)) (rescale r (b 3)) g

open RootTest

variable {P : V → Prop}

lemma four_checks (hs : 0 < s) (hl : 0 < l)
    (he : s * short A B C D (miss P) + l * long A B C D (miss P) = 0) :
    P ((2:ℝ) • A) ∧ P ((2:ℝ) • B) ∧ P ((2:ℝ) • C) ∧ P ((2:ℝ) • D) ∧
    P (A+(B+C+D)) ∧ P (A-B) ∧ P (A-C) ∧ P (A-D) := by
  have hp (x y : V) : 0 ≤ pair (miss P) x y := add_nonneg (ge _ _) (ge _ _)
  unfold short long at he
  have hz (x : ℝ) (hx : 0 < x) (a : ℝ) : x*a = 0 ↔ a = 0 :=
    (mul_eq_zero.trans (or_iff_right hx.ne'))
  simp (disch := repeat' first | apply hp | apply ge | apply add_nonneg | apply mul_nonneg | exact hs.le | exact hl.le)
    only [add_eq_zero_iff_of_nonneg,hz _ hs,hz _ hl,pairs,zero_iff] at he
  tauto

namespace FFamily
variable (h : FFamily r s l b R)
include h

lemma check (hs : Simple R) (hp : RootTest P) (ht : ∀ i, P (R i).a) :
    (∀ i, P ((2:ℝ) • rescale r (b i))) ∧
    P (rescale r (b 0 + b 1 + b 2 + b 3)) ∧ ∀ i, P (rescale r (b 0 - b i)) := by
  have he := (RootTest.check hs _).mp ht
  rw [h.rows _ hp.even] at he
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := four_checks h.short h.long he
  refine ⟨?_,?_,?_⟩
  · intro i;fin_cases i <;> assumption
  · simpa only [rescale,smul_add,add_assoc] using h₅
  intro i
  fin_cases i
  · simpa [rescale] using hp.zero
  · simpa [rescale,smul_sub] using h₆
  · simpa [rescale,smul_sub] using h₇
  simpa [rescale,smul_sub] using h₈

end FFamily
end
end PolarHeat.ClassicalType
