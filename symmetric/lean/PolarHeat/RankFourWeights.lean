/-
The support trichotomy and the four-unit comparison in rank four.
-/
import PolarHeat.EvenSupport

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {f : Fin (3+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (3+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

namespace Full

lemma small_four (h : Chart r f) (hx : integerOn (half f) x) (hn : x ≠ 0)
    (hl : ∀ i, magnitude f x i < 2) : Middle f x ∨ magnitude f x = fun _ => 1 := by
  obtain ⟨p,hp,he⟩ := even_support hx hl
  have h₀ : #p ≠ 0 := by
    intro e
    apply hn
    apply h.coordinate_ext
    intro i
    rw [inner_zero_left,← abs_eq_zero,← magnitude,he,card_eq_zero.mp e]
    simp
  have hu : #p ≤ 4 := by simpa using card_le_univ p
  rcases (show #p = 2 ∨ #p = 4 by have := Nat.even_iff.mp hp;omega) with ht|ht
  · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ht
    refine .inl ⟨i,j,hij,?_⟩
    ext1 k
    rw [he]
    simp only [duad,unit,Pi.add_apply,mem_insert,mem_singleton]
    split_ifs <;> grind
  have h₁ := eq_univ_of_card p (by rw [Fintype.card_fin];exact ht)
  right
  ext1 i
  simp [he,h₁]

lemma price_four : price m s (fun _ : Fin (3+1) => 1) = 4 + 6*m + 2*s := by
  have he := price_sorted (m := m) (s := s) (l := 0)
    (a := fun _ : Fin (3+1) => 1) (fun _ _ _ => le_rfl)
  rw [mul_zero,add_zero] at he
  rw [he,Fin.sum_univ_four]
  norm_num
  ring

lemma price_dbl : twicePrice 3 m (0+2*l) = 4+6*m+2*l := by
  norm_num [twicePrice]

end Full

end
end PolarHeat.ClassicalType
