/-
Signed coordinate permutations preserve the candidate short, double and middle forms.
-/
import PolarHeat.DifferenceReflections

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

namespace Signed

def Single (p : Fin m → V) (x : V) := ∃ i, x = p i ∨ x = -p i

def Middle (p : Fin m → V) (x : V) := ∃ i j, i ≠ j ∧
    (x = p i - p j ∨ x = p i + p j ∨ x = -(p i + p j))

def Form (p : Fin m → V) (x : V) := Single p x ∨ (∃ y, Single p y ∧ x = (2:ℝ) • y) ∨ Middle p x

omit [InnerProductSpace ℝ V] in
theorem Single.neg (hx : Single p x) : Single p (-x) := by
  obtain ⟨i,rfl|rfl⟩ := hx
  · exact ⟨i,Or.inr rfl⟩
  exact ⟨i,Or.inl (neg_neg _)⟩

omit [InnerProductSpace ℝ V] in
theorem Middle.neg (hx : Middle p x) : Middle p (-x) := by
  obtain ⟨i,j,h,rfl|rfl|rfl⟩ := hx
  · exact ⟨j,i,h.symm,Or.inl (neg_sub ..)⟩
  · exact ⟨i,j,h,Or.inr (Or.inr rfl)⟩
  exact ⟨i,j,h,Or.inr (Or.inl (neg_neg _))⟩

theorem Form.neg (hx : Form p x) : Form p (-x) := by
  rcases hx with h|⟨y,hy,rfl⟩|h
  · exact Or.inl h.neg
  · exact Or.inr (Or.inl ⟨_,hy.neg,(smul_neg _ _).symm⟩)
  exact Or.inr (Or.inr h.neg)

def SignedMap (p : Fin m → V) (U : V ≃ₗᵢ[ℝ] V) :=
  ∃ e : Equiv.Perm (Fin m), ∀ i, U (p i) = p (e i) ∨ U (p i) = -p (e i)

namespace SignedMap
variable {U : V ≃ₗᵢ[ℝ] V} (h : SignedMap p U)
include h

theorem single (hx : Single p x) : Single p (U x) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨i,rfl|rfl⟩ := hx
  · exact ⟨_,he i⟩
  rw [map_neg]
  exact Single.neg ⟨_,he i⟩

theorem difference (hij : i ≠ j) : Middle p (U (p i-p j)) := by
  obtain ⟨e,he⟩ := h
  rw [map_sub]
  rcases he i with hi|hi <;> rcases he j with hj|hj <;> rw [hi,hj]
  · exact ⟨_,_,e.injective.ne hij,Or.inl rfl⟩
  · exact ⟨_,_,e.injective.ne hij,Or.inr (Or.inl (sub_neg_eq_add ..))⟩
  · exact ⟨_,_,e.injective.ne hij,Or.inr (Or.inr (by abel))⟩
  exact ⟨_,_,e.injective.ne hij.symm,Or.inl (by abel)⟩

theorem sum (hij : i ≠ j) : Middle p (U (p i+p j)) := by
  obtain ⟨e,he⟩ := h
  rw [map_add]
  rcases he i with hi|hi <;> rcases he j with hj|hj <;> rw [hi,hj]
  · exact ⟨_,_,e.injective.ne hij,Or.inr (Or.inl rfl)⟩
  · exact ⟨_,_,e.injective.ne hij,Or.inl (by abel)⟩
  · exact ⟨_,_,e.injective.ne hij.symm,Or.inl (by abel)⟩
  exact ⟨_,_,e.injective.ne hij,Or.inr (Or.inr (by abel))⟩

theorem preserves (hx : Form p x) : Form p (U x) := by
  rcases hx with h1|⟨y,hy,rfl⟩|⟨i,j,hij,rfl|rfl|rfl⟩
  · exact Or.inl (h.single h1)
  · exact Or.inr (Or.inl ⟨_,h.single hy,map_smul ..⟩)
  · exact Or.inr (Or.inr (h.difference hij))
  · exact Or.inr (Or.inr (h.sum hij))
  rw [map_neg]
  exact Or.inr (Or.inr (h.sum hij).neg)

end SignedMap

end Signed

end
end PolarHeat.Dynkin
