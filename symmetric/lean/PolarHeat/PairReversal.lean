/-
Two successive coordinate sign changes join weights of the same parity.
-/
import PolarHeat.MixedTerm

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

lemma Chart.change_two (h : Chart r f) (ha : Paired f A)
    (hi : i ∉ p) (hj : j ∉ p) (he : i ≠ j) :
    A.c (signedSpin r f (insert i (insert j p))) = A.c (signedSpin r f p) := by
  obtain ⟨T,ht,hu⟩ := ha.flip i j he
  rw [← A.reflect ht (signedSpin r f p)]
  congr 1
  apply h.coordinate_ext
  intro k
  have hb := T.inner_map_map (signedSpin r f p) (f k)
  rw [hu,h.signs] at hb
  rw [h.signs]
  by_cases e : k = i
  · subst k
    simp [hi] at hb
    simp only [mem_insert,true_or,ite_true]
    linarith
  by_cases e' : k = j
  · subst k
    simp [hj] at hb
    simp only [mem_insert,true_or,or_true,ite_true]
    linarith
  simp only [e,e',false_or,ite_false] at hb
  simp only [mem_insert,e,e',false_or]
  exact hb.symm

lemma Chart.change_one (h : Chart r f) (ha : Paired f A) (i j) :
    A.c (signedSpin r f {i}) = A.c (signedSpin r f {j}) := by
  obtain ⟨T,ht,hu⟩ := ha.swap i j
  rw [← A.reflect ht (signedSpin r f {i})]
  congr 1
  apply h.coordinate_ext
  intro k
  obtain ⟨b,rfl⟩ := (Equiv.swap i j).surjective k
  rw [← hu,T.inner_map_map,hu,h.signs,h.signs]
  simp only [mem_singleton,Equiv.swap_apply_eq_iff,Equiv.swap_apply_right]

end
end PolarHeat.ClassicalType
