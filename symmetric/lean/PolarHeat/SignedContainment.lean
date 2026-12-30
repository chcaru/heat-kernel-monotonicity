/-
From the simple signed labels and the doubled-ray test, bound the entire root support.
-/
import PolarHeat.AxisReflections

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

open Signed
namespace Equiaxial
variable (h : Equiaxial ρ 0 p)
include h

theorem axis_map (ht : t ≠ 0) (i : Fin m) : SignedMap p (reflect (t • p i)) := by
  refine ⟨Equiv.refl _,?_⟩
  intro k
  rw [h.axis ht]
  split
  · exact Or.inr rfl
  exact Or.inl rfl

theorem sum_map (hne : i ≠ j) : SignedMap p (reflect (p i+p j)) := by
  refine ⟨Equiv.swap i j,?_⟩
  intro k
  rw [h.exchange hne]
  split
  · exact Or.inr rfl
  rename_i hn
  rw [Equiv.swap_apply_of_ne_of_ne (not_or.mp hn).1 (not_or.mp hn).2]
  exact Or.inl rfl

theorem signed_map (ha : Form p a) : SignedMap p (reflect a) := by
  rcases ha with ⟨i,rfl|rfl⟩|⟨_,⟨i,rfl|rfl⟩,rfl⟩|⟨i,j,hn,rfl|rfl|rfl⟩
  · simpa using h.axis_map one_ne_zero i
  · rw [ClassicalType.Band.neg_reflect];simpa using h.axis_map one_ne_zero i
  · exact h.axis_map two_ne_zero i
  · rw [smul_neg,ClassicalType.Band.neg_reflect];exact h.axis_map two_ne_zero i
  · exact ⟨Equiv.swap i j,fun k => Or.inl (h.swap hn k)⟩
  · exact h.sum_map hn
  rw [ClassicalType.Band.neg_reflect]
  exact h.sum_map hn

theorem contains (f : Frame R q) (hs : ∀ x ∈ base R q, Form p x)
    (hd : ∀ x ∈ base R q, (2:ℝ) • x ∈ roots R → Signed.Single p x) (hx : x ∈ roots R) : Form p x :=
  f.orbit hs (fun y hy ht => Or.inr (Or.inl ⟨y,hd y hy ht,rfl⟩))
    (fun _ => Form.neg) (fun _ ha _ _ => (h.signed_map (hs _ ha)).preserves) hx

end Equiaxial

end
end PolarHeat.Dynkin
