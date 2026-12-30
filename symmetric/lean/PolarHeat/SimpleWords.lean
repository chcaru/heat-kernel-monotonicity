/-
Every element of the reflection group is a product of reflections in simple roots.
-/
import PolarHeat.WeylConjugacy
import PolarHeat.SimpleGeneration

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

inductive Word (R : ι → Factor V) (q : V) : (V ≃ₗᵢ[ℝ] V) → ℕ → Prop
  | one : Word R q 1 0
  | prepend {U : V ≃ₗᵢ[ℝ] V} {n : ℕ} {a : V} (ha : a ∈ base R q) (h : Word R q U n) :
      Word R q (reflect a * U) (n+1)

namespace Word

omit [Fintype ι] in
theorem join (h : Word R q U m) (k : Word R q T n) : Word R q (U*T) (n+m) := by
  induction h with
  | one => simpa
  | prepend ha _ ih =>
    rw [mul_assoc,← add_assoc]
    exact prepend ha ih

theorem reflection (b : Oriented R q) (hx : x ∈ roots R) : ∃ n, Word R q (reflect x) n := by
  have single (a : V) (ha : a ∈ base R q) : Word R q (reflect a) 1 :=
    by simpa using prepend ha one
  refine b.orbit (P := fun x => ∃ n, Word R q (reflect x) n)
    (fun _ ha => ⟨1,single _ ha⟩) (fun _ ha _ => ⟨1,by rw [refl_double];exact single _ ha⟩)
    (fun x h => by rw [ClassicalType.Band.neg_reflect];exact h) ?_ hx
  rintro a ha y _ ⟨n,h⟩
  have he := congrArg (· * reflect a) (refl_conjugate (reflect a) y)
  rw [mul_assoc,refl_square,mul_one] at he
  rw [he]
  exact ⟨_,(prepend ha h).join (single _ ha)⟩

theorem exists_word (b : Oriented R q) (g : group R) : ∃ n, Word R q g.val n := by
  refine group.generate (P := fun U => ∃ n, Word R q U n) ⟨0,one⟩ ?_ g.property
  rintro i T _ ⟨n,h⟩
  obtain ⟨m,hm⟩ := reflection b (show (R i).a ∈ roots R from ⟨i,.inl rfl⟩)
  exact ⟨_,hm.join h⟩

end Word

end
end PolarHeat.Harmonic
