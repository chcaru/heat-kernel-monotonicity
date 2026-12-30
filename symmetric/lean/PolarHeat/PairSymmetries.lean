/-
Packet symmetry under coordinate swaps and pairs of sign changes, also in type D.
-/
import PolarHeat.SignedReflections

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

structure Paired (f : Fin (n+1) → V) (A : Packet V) : Prop where
  swap : ∀ i j, ∃ T : V ≃ₗᵢ[ℝ] V, A.Symmetry T ∧ ∀ k, T (f k) = f (Equiv.swap i j k)
  flip : ∀ i j, i ≠ j → ∃ T : V ≃ₗᵢ[ℝ] V, A.Symmetry T ∧
    ∀ k, T (f k) = if k = i ∨ k = j then -f k else f k

def Exchange (r : ℝ) (f : Fin (n+1) → V) (A : Packet V) :=
  ∀ i j, i ≠ j → A.Symmetry (transposition r f i j) ∧ A.Symmetry (exchangeNeg r f i j)

lemma Chart.paired (h : Chart r f) (ha : Exchange r f A) : Paired f A := by
  constructor
  · intro i j
    rcases eq_or_ne i j with rfl|he
    · exact ⟨LinearIsometryEquiv.refl ℝ V,fun _ => rfl,fun k => by simp⟩
    exact ⟨_,(ha _ _ he).1,h.transposes _ _⟩
  intro i j he
  obtain ⟨h₁,h₂⟩ := ha _ _ he
  refine ⟨(exchangeNeg r f i j).trans (transposition r f i j),
    fun x => (h₁ _).trans (h₂ x),fun k => ?_⟩
  rw [LinearIsometryEquiv.trans_apply,h.exchanges]
  split
  · rw [map_neg,h.transposes,Equiv.swap_apply_self]
  next e =>
    rw [h.transposes,Equiv.swap_apply_of_ne_of_ne (not_or.mp e).1 (not_or.mp e).2]

lemma Family.symmetries (h : Family r s l m f R) (hs : Simple R) (ha : A.Symmetric R) :
    Occurs f r s l (fun v => A.Symmetry (Harmonic.reflect v)) := by
  refine (h.check hs (P := fun v => A.Symmetry (Harmonic.reflect v)) ?_).mp ha
  constructor
  · intro x
    simp [reflect_eq,height_eq]
  intro v
  have he : Harmonic.reflect (-v) = Harmonic.reflect v := by
    ext x
    simp [reflect_eq,height_eq,neg_div]
  rw [he]

lemma Family.paired (h : Family r s l m f R) (hs : Simple R) (ha : A.Symmetric R) :
    Paired f A := h.toChart.paired (h.symmetries hs ha).2.2

end
end PolarHeat.ClassicalType
