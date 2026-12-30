/-
All coefficients on the two-coordinate root shell agree under paired symmetries.
-/
import PolarHeat.IndexedOrbit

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

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

lemma Paired.plus_swap (h : Paired f A) (a b i j) :
    A.c (plus r f i j) = A.c (plus r f (Equiv.swap a b i) (Equiv.swap a b j)) := by
  obtain ⟨T,ht,he⟩ := h.swap a b
  rw [← A.reflect ht (plus r f i j)]
  simp [plus,rescale,he]

lemma Paired.plus_equal (h : Paired f A) {a b : Fin (n+1)} (he : i ≠ j) (hb : a ≠ b) :
    A.c (plus r f i j) = A.c (plus r f a b) := by
  let k := Equiv.swap i a j
  have hk : a ≠ k := by
    simpa [k] using (Equiv.swap i a).injective.ne he
  rw [h.plus_swap i a,Equiv.swap_apply_left,h.plus_swap k b,
    Equiv.swap_apply_of_ne_of_ne hk hb]
  change A.c (plus r f a (Equiv.swap k b k)) = _
  rw [Equiv.swap_apply_left]

lemma Paired.minus_equal (h : Paired f A) (hn : 2 ≤ n) (he : i ≠ j) :
    A.c (minus r f i j) = A.c (plus r f i j) := by
  obtain ⟨k,hk,hk'⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra! hh
    have hc : (univ : Finset (Fin (n+1))) ⊆ {i,j} := by
      intro k _
      simpa only [mem_insert,mem_singleton] using or_iff_not_imp_left.mpr (hh k)
    have ht := card_le_card hc
    simp [he] at ht
    omega
  obtain ⟨T,ht,hu⟩ := h.flip j k (Ne.symm hk')
  rw [← A.reflect ht (minus r f i j)]
  simp [minus,plus,rescale,hu,he,Ne.symm hk,sub_eq_add_neg]

end
end PolarHeat.ClassicalType
