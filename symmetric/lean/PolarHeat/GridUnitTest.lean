/-
Positive weights can be dropped from two rows of the root list.
-/
import PolarHeat.GridMembership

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

theorem labels_of_rows (h : Arrangement R) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : ∀ g : V → ℝ, Function.Even g → mass R g = a * total u S g + b * total u T g) :
    Labels (roots R) u (S ++ T) := by
  intro x
  have hn := atoms x u S
  have hm := atoms x u T
  rw [← h.active,mult,hr _ (atom_even _),
    either_pos (mul_nonneg ha.le hn.1) (mul_nonneg hb.le hm.1),
    mul_pos_iff_of_pos_left ha,mul_pos_iff_of_pos_left hb,hn.2,hm.2]
  simp only [List.mem_append,or_and_right,exists_or]

omit [Fintype ι] in
theorem Labels.member (h : Labels (roots R) u (S ++ T)) (hc : ∀ α ∈ D, α ∈ S ++ T ∨ -α ∈ S ++ T)
    (ha : α ∈ D) : combine u α ∈ roots R := by
  apply (h _).mpr
  rcases hc α ha with e|e
  · exact ⟨_,e,Or.inl rfl⟩
  exact ⟨_,e,Or.inr (by rw [combine_neg,neg_neg])⟩

end Grid
end
end PolarHeat.Dynkin
